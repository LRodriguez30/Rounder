const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { WebSocketServer, WebSocket } = require('ws');

const PORT = process.env.PORT || 3000;
const TRACK_SIZE = 36;
const MAX_PLAYERS = 4;

const RECONNECT_MS = 30000;      // tolerancia de reconexión
const DICE_TIMEOUT_MS = 12000;   // tiempo máximo para tirar el dado
const DICE_PAUSE_MS = 3000;      // pausa para ver un empate
const DICE_REVEAL_MS = 4200;     // pausa para ver el orden final
const POWER_REVEAL_MS = 5600;    // tragaperras de poderes
const INTRO_MS = 3600;           // animación «Es el turno de…» (nadie juega)
const TURN_GRACE_MS = 500;       // pausa antes de anunciar el siguiente turno
const TURN_INTRO_MS = 1700;      // anuncio del turno en cada cambio

// Tiempos de animación (el cliente usa los mismos valores).
const STEP_BASE = 650;   // por carta jugada
const STEP_PER = 230;    // por casilla recorrida
const MOVE_PER = 200;
const MOVE_CAP = 2400;
const CHAIN_MS = { capture: 1300, cell: 1900, used: 700, retreat: 1200 };

const movementMs = steps =>
  (steps || []).reduce(
    (t, st) => t + STEP_BASE + STEP_PER * Math.abs(st.amount),
    0
  );

const movesMs = moves =>
  moves?.length
    ? Math.min(
        MOVE_CAP,
        MOVE_PER * Math.max(...moves.map(m => Math.abs(m.to - m.from)))
      ) + 300
    : 0;

const rouletteMs = n => n * 3800 + (n - 1) * 1100 + 2900;

// Tiempo que dura la animación de una acción (la partida espera).
function actionDelay(a) {
  let ms = TURN_GRACE_MS;
  if (!a) return ms;

  ms += a.moveMs || 0;
  (a.chain || []).forEach(ev => { ms += ev.ms || 0; });

  if (a.roulette) ms += rouletteMs(a.roulette.spins.length) + 1500;

  if (a.skipped?.length) ms += a.skipped.length * 1000 + 1000;

  if (a.type === 'draw' || a.type === 'rare' || a.selfDraw || a.victimLoses) {
    ms += 900;
  }

  if (a.announcementSub) ms += 1400;

  return ms;
}

// ------------------------------------------
// PARTIDA PERSONALIZADA
// ------------------------------------------
// Frecuencia de cada carta especial: 0 = prohibida, 0.5 = rara,
// 1 = normal, 2 = frecuente, 3 = muy frecuente.
const LEVELS = [0, 0.5, 1, 2, 3];
const SPECIAL_KEYS = ['S', 'R', 'M2', 'M4', 'M6', 'W', 'P2', 'P4', 'X', 'F', 'K'];

const DEFAULT_SETTINGS = {
  scoring: true,
  size: 36,            // casillas del tablero
  handLimit: 15,       // máximo de cartas en mano (0 = sin límite)
  captureMode: 'lap',  // 'lap' = al inicio de la vuelta, 'steps' = retrocede casillas
  specials: { S: 1, R: 1, M2: 1, M4: 1, M6: 1, W: 1, P2: 1, P4: 0.5, X: 0.5, F: 0.5, K: 1 }
};

const MIN_SIZE = 18;
const MAX_SIZE = 72;

const MAX_LAPS = 20;

// Sistema de puntaje (ajustable).
const SCORE = {
  progressMax: 40,   // puntos por avance (40 = completar todas las vueltas)
  combo: 3,          // por cada combo (UNO, desmoche, escalera, racha)
  card: 1,           // por cada carta jugada
  special: 2,        // por cada carta especial jugada
  bonusFirst: 20,    // llegar primero a la meta
  bonusCategory: 10  // más combos / más cartas / más especiales
};

function sanitizeSettings(input, current) {
  const out = {
    scoring: current.scoring,
    size: current.size,
    handLimit: current.handLimit,
    captureMode: current.captureMode,
    specials: { ...current.specials }
  };

  if (input) {
    const size = Math.floor(Number(input.size));

    if (Number.isFinite(size) && input.size !== undefined) {
      out.size = Math.max(MIN_SIZE, Math.min(MAX_SIZE, size));
    }

    if (input.handLimit !== undefined) {
      const limit = Math.floor(Number(input.handLimit));

      if (Number.isFinite(limit)) {
        out.handLimit = limit <= 0 ? 0 : Math.max(5, Math.min(30, limit));
      }
    }

    if (['lap', 'steps'].includes(input.captureMode)) {
      out.captureMode = input.captureMode;
    }
  }

  if (input && typeof input.scoring === 'boolean') {
    out.scoring = input.scoring;
  }

  if (input?.specials && typeof input.specials === 'object') {
    for (const key of SPECIAL_KEYS) {
      const value = Number(input.specials[key]);
      if (LEVELS.includes(value)) out.specials[key] = value;
    }
  }

  return out;
}

const rooms = new Map();
let nextCardId = 1;

const COLORS = ['red', 'blue', 'green', 'gold'];
const COLOR_NAMES = ['CORAL', 'AZUL', 'VERDE', 'ORO'];

// ------------------------------------------
// REGLAS PENDIENTES DE DECISIÓN
// ------------------------------------------
// null = sin decidir (se acepta cualquier mezcla de colores).
// Cuando decidas la regla, cambia el valor aquí y se aplica en un solo lugar.
// El cliente recibe estos valores en cada estado (state.rules).
const PENDING = {
  // Resuelto: la escalera acepta cualquier mezcla; si es de un solo color
  // se llama "escalera de color" y da más premio. (null = sin restricción)
  ladderSameColor: null,
  // ¿La escalera debe encajar con la carta superior? (supuesto actual: sí,
  // al menos una carta debe encajar, igual que UNO y desmoche)
  ladderMustFitTop: true
  // Mico arriba / mico abajo: sin regla definida. Ver COMBOS.
};

const POWERS = {
  sprint: { name: 'Impulso', description: 'Avanza 3 casillas.' },
  shield: { name: 'Escudo', description: 'Bloquea tu próxima captura.' },
  swap: { name: 'Atajo', description: 'Saltas hasta quien va justo delante (máximo 10 casillas).' },
  fortune: { name: 'Fortuna', description: 'Robas 2 cartas y avanzas 1 casilla.' },
  rewind: { name: 'Retroceso', description: 'Tu rival más adelantado retrocede 6 casillas.' },
  shift: { name: 'Cambio de evento', description: 'Reemplaza el evento activo por otro.' },
  harvest: { name: 'Cosecha', description: 'Robas 2 cartas al inicio de tus próximos 5 turnos.' },
  turbo: { name: 'Turbo', description: 'Tus próximas 3 jugadas con números avanzan 2 casillas más.' },
  fortress: { name: 'Fortaleza', description: 'Durante 4 turnos nadie puede capturarte ni hacerte retroceder.' }
};

// Casillas de evento: afectan a todos los jugadores al caer en ellas.
const CELL_INFO = {
  storm: { name: 'Tormenta', description: 'Todos retroceden 3 casillas.' },
  gift: { name: 'Lluvia de cartas', description: 'Todos roban una carta.' },
  tax: { name: 'Aduana', description: 'Todos pierden una carta.' },
  magnet: { name: 'Imán de rezagados', description: 'Quien va último avanza 4 casillas.' },
  whirl: { name: 'Torbellino', description: 'Todos rotan de posición.' },
  reverse: { name: 'Remolino', description: 'Se invierte el sentido de los turnos.' },
  bounty: { name: 'Botín', description: 'Quien cae gana un poder; los demás roban una carta.' },
  roulette: { name: 'Ruleta', description: 'La Ruleta de Rounder elige un evento.' },
  cache: { name: 'Cofre raro', description: 'Quien cae saca 2 cartas raras (+2 o +4).' }
};

const MAX_POWERS = 3; // poderes que puedes guardar a la vez

const EVENTS = [
  { id: 'tailwind', name: 'Viento favorable', description: 'Las cartas numéricas avanzan una casilla adicional.', kind: 'bonus' },
  { id: 'rough', name: 'Terreno inestable', description: 'Las capturas hacen retroceder 9 casillas.', kind: 'rough' },
  { id: 'festival', name: 'Festival de cartas', description: 'Cada carta jugada te permite robar una carta adicional.', kind: 'draw' },
  { id: 'sprint', name: 'Impulso general', description: 'Las cartas numéricas avanzan dos casillas adicionales.', kind: 'sprint' },
  { id: 'calm', name: 'Zona segura', description: 'Las capturas quedan desactivadas temporalmente.', kind: 'safe' },
  { id: 'chaos', name: 'Cambio de sentido', description: 'El orden de los turnos se invierte temporalmente.', kind: 'reverse' },
  { id: 'headwind', name: 'Viento en contra', description: 'Las jugadas numéricas avanzan una casilla menos.', kind: 'headwind' },
  { id: 'wild', name: 'Comodín salvaje', description: 'Puedes jugar cualquier carta sin coincidir con el color o valor.', kind: 'wild' },
  { id: 'blackout', name: 'Apagón', description: 'Los poderes especiales quedan desactivados.', kind: 'blackout' },
  { id: 'color-ban', name: 'Prohibición de color', description: 'No puedes jugar cartas del color seleccionado.', kind: 'color-ban' }
];

// ------------------------------------------
// UTILIDADES
// ------------------------------------------

const send = (ws, data) => {
  if (ws && ws.readyState === WebSocket.OPEN) {
    ws.send(JSON.stringify(data));
  }
};

const online = player =>
  !!player && !!player.ws && player.ws.readyState === WebSocket.OPEN;

const isLocked = room => Date.now() < (room.turnLockUntil || 0);

const onlineCount = room => room.players.filter(online).length;

const indexOf = (room, ws) => room.players.findIndex(p => p.ws === ws);

const shuffle = array => {
  for (let i = array.length - 1; i > 0; i--) {
    const j = Math.floor(Math.random() * (i + 1));
    [array[i], array[j]] = [array[j], array[i]];
  }
  return array;
};

const numeric = card => typeof card?.value === 'number';

// Casillas que avanza una carta: números = su valor, K = 3, resto = 2.
const amountOf = card =>
  numeric(card) ? card.value : card.value === 'K' ? 3 : 2;

// Cartas raras: +2 y +4. Solo se consiguen en casillas de cofre.
const isRare = card => /^P\d$/.test(String(card?.value));

function safeEqual(a, b) {
  const x = Buffer.from(String(a));
  const y = Buffer.from(String(b));
  return x.length === y.length && crypto.timingSafeEqual(x, y);
}

function makeDeck(settings = DEFAULT_SETTINGS) {
  const sp = settings.specials;
  const deck = [];

  for (let color = 0; color < 4; color++) {
    for (let value = 1; value <= 6; value++) {
      deck.push({ id: nextCardId++, color, value });
      deck.push({ id: nextCardId++, color, value });
    }
  }

  // Especiales: 4 copias en total con frecuencia "normal" (una por color).
  for (const value of ['S', 'R', 'M2', 'M4', 'M6', 'X', 'F', 'K']) {
    const copies = Math.round(4 * (sp[value] ?? 1));

    for (let k = 0; k < copies; k++) {
      deck.push({ id: nextCardId++, color: k % 4, value });
    }
  }

  // Ruleta de Rounder: carta negra (2 copias con frecuencia normal).
  const wild = Math.round(2 * (sp.W ?? 1));

  for (let k = 0; k < wild; k++) {
    deck.push({ id: nextCardId++, color: 4, value: 'W' });
  }

  return shuffle(deck);
}

const handCap = room => {
  const limit = room?.settings?.handLimit;
  return limit > 0 ? limit : Infinity;
};

// Roba hasta el límite de mano. Devuelve cuántas cartas entraron.
function draw(room, player, amount = 1) {
  let drawn = 0;

  for (let i = 0; i < amount; i++) {
    if (player.hand.length >= handCap(room)) break;

    if (!room.deck.length) room.deck = makeDeck(room.settings);

    player.hand.push(room.deck.pop());
    drawn++;
  }

  return drawn;
}

function newPlayer(ws, { name, statue, color, power }) {
  return {
    id: crypto.randomUUID(),
    token: crypto.randomBytes(24).toString('hex'),
    name,
    ws,
    statue,
    color,
    startPower: null,
    powers: [],
    stats: { combos: 0, cards: 0, specials: 0 },
    statuses: {},
    size: TRACK_SIZE,
    used: new Set(),
    hand: [],
    progress: 0,
    position: 0,
    shield: false,
    skip: null,         // bloqueo pendiente: 'S' | 'R'
    skippedMark: null,  // bloqueo ya aplicado, visible hasta que le toque otra vez
    lastSeq: 0,
    dropTimer: null
  };
}

// ------------------------------------------
// COLOCACIÓN DE CARTAS
// ------------------------------------------

function bannedColor(room) {
  return room?.event?.kind === 'color-ban' ? room.event.color : null;
}

function fits(card, top, room = null) {
  if (!card || !top) return false;

  // La Ruleta y las cartas raras (negras) se pueden jugar siempre.
  if (card.value === 'W' || isRare(card)) return true;

  if (room?.event?.kind === 'wild') return true;

  if (
    room?.event?.kind === 'color-ban' &&
    card.color === room.event.color
  ) {
    return false;
  }

  return card.color === top.color || card.value === top.value;
}

function nextOnline(room, fromIndex, steps = 1) {
  const count = room.players.length;
  let index = fromIndex;
  let moved = 0;
  let guard = 0;

  while (moved < steps && guard < count * (steps + 2)) {
    index = (index + room.direction + count) % count;
    guard++;
    if (online(room.players[index])) moved++;
  }

  return index;
}

// Estados de varios turnos que se aplican cuando empieza el turno del jugador.
function onTurnStart(room, idx) {
  const p = room.players[idx];
  let drawn = 0;

  if (p.statuses.harvest > 0) {
    draw(room, p, 2);
    drawn = 2;
    p.statuses.harvest--;
    if (!p.statuses.harvest) delete p.statuses.harvest;
  }

  if (p.statuses.fortress > 0) {
    p.statuses.fortress--;
    if (!p.statuses.fortress) delete p.statuses.fortress;
  }

  return drawn;
}

// Deja room.turn en un jugador conectado que no esté bloqueado.
// Consume los bloqueos pendientes y devuelve los índices omitidos.
function settleTurn(room) {
  const n = room.players.length;
  const omitted = [];
  const reasons = {};
  let startDraws = 0;
  let idx = room.turn;
  let guard = 0;

  while (guard++ < n * 3) {
    const p = room.players[idx];

    if (online(p)) {
      if (p.skip) {
        omitted.push(idx);
        reasons[idx] = p.skip;
        p.skip = null;
      } else {
        p.skippedMark = null;
        startDraws = onTurnStart(room, idx);
        break;
      }
    }

    idx = (idx + room.direction + n) % n;
  }

  room.turn = idx;
  room.drew = false;
  room.skipReasons = reasons;
  room.turnStart = startDraws ? { index: idx, count: startDraws } : null;
  return omitted;
}

function advanceTurn(room, fromIndex) {
  const n = room.players.length;
  room.turn = (fromIndex + room.direction + n) % n;
  return settleTurn(room);
}

function advance(player, amount, target) {
  const size = player.size || TRACK_SIZE;
  const before = player.progress;

  player.progress = Math.max(
    0,
    Math.min(target, player.progress + amount)
  );

  player.position = player.progress % size;

  const laps = Math.floor(player.progress / size) - Math.floor(before / size);

  // Al completar una vuelta se reinician las casillas usadas.
  if (laps > 0) player.used = new Set();

  return { from: before, to: player.progress, laps };
}

// Un retroceso nunca pasa del inicio de la vuelta actual.
function retreat(player, amount) {
  const size = player.size || TRACK_SIZE;
  const before = player.progress;
  const lapStart = Math.floor(before / size) * size;

  player.progress = Math.max(lapStart, before - amount);
  player.position = player.progress % size;

  return { from: before, to: player.progress };
}

// ------------------------------------------
// EVENTOS
// ------------------------------------------

function getRemainingLaps(room) {
  const maxProgress = Math.max(
    0,
    ...room.players.map(player => player.progress || 0)
  );

  return Math.max(
    1,
    Math.ceil((room.target - maxProgress) / (room.size || TRACK_SIZE))
  );
}

function getColorBanDuration(room) {
  const remaining = getRemainingLaps(room);

  if (remaining >= 4) return 2;
  if (remaining === 3) return 4;
  if (remaining === 2) return 6;

  return 8;
}

function clearEvent(room) {
  if (!room.event) return;

  if (room.event.kind === 'reverse') {
    room.direction *= -1;
  }

  room.lastEventId = room.event.id;
  room.event = null;
  room.eventTurns = 0;
}

// Crea un evento nuevo. Solo se llama cuando no hay uno activo.
function createEvent(room, forcedId = null, long = false) {
  const pool = EVENTS.filter(e => e.id !== room.lastEventId);
  const list = pool.length ? pool : EVENTS;

  const selected =
    EVENTS.find(e => e.id === forcedId) ||
    list[Math.floor(Math.random() * list.length)];

  room.event = { ...selected };

  if (room.event.kind === 'color-ban') {
    room.event.color = Math.floor(Math.random() * COLORS.length);
    room.event.colorName = COLOR_NAMES[room.event.color];

    room.eventTurns = getColorBanDuration(room) * (long ? 2 : 1);
    room.event.turns = room.eventTurns;
  } else {
    room.eventTurns = long
      ? Math.max(4, onlineCount(room) * 2)
      : Math.max(2, onlineCount(room));
  }

  room.event.long = long;

  if (room.event.kind === 'reverse') {
    room.direction *= -1;
  }
}

function finishTurn(room, currentIndex) {
  room.turnCount++;

  // 1) Gastar un turno del evento activo.
  if (room.event && room.eventTurns > 0) {
    room.eventTurns--;
    if (room.eventTurns <= 0) clearEvent(room);
  }

  // 2) Al cerrar una ronda, crear un evento solo si no hay uno activo.
  //    Así no se pisa un evento en curso ni se borra uno recién creado.
  const count = onlineCount(room);

  if (count > 0 && !room.event && room.turnCount % count === 0) {
    createEvent(room);
  }

  // 3) Pasar el turno saltando bloqueados y desconectados.
  const omitted = advanceTurn(room, currentIndex);

  if (room.lastAction) {
    room.lastAction.skipped = omitted;
    room.lastAction.skipReasons = room.skipReasons;
    room.lastAction.startDraw = room.turnStart || null;

    // El siguiente turno empieza cuando terminan todas las animaciones.
    room.turnLockUntil =
      Date.now() + actionDelay(room.lastAction) + TURN_INTRO_MS;
  }
}

// ------------------------------------------
// MOVIMIENTO Y CAPTURAS
// ------------------------------------------

function captureAt(room, attackerIndex, destination) {
  const none = { message: null, hit: false };

  if (room.event?.kind === 'safe' || destination % 6 === 0) {
    return none;
  }

  const attacker = room.players[attackerIndex];

  for (let i = 0; i < room.players.length; i++) {
    if (i === attackerIndex || !online(room.players[i])) continue;

    const rival = room.players[i];

    if (rival.progress > 0 && rival.position === destination) {
      if (rival.statuses?.fortress > 0) {
        return {
          message: `${rival.name} está protegido por su Fortaleza.`,
          hit: false
        };
      }

      if (rival.shield) {
        rival.shield = false;
        return {
          message: `${rival.name} bloqueó la captura con su escudo.`,
          hit: false
        };
      }

      const mode = room.settings.captureMode;
      const move =
        mode === 'lap'
          ? retreat(rival, Infinity)
          : retreat(rival, room.event?.kind === 'rough' ? 9 : 6);

      return {
        message:
          mode === 'lap'
            ? `${attacker.name} capturó a ${rival.name}: vuelve al inicio de la vuelta.`
            : `${attacker.name} capturó a ${rival.name}: retrocede ${move.from - move.to} casillas.`,
        hit: true,
        victim: i,
        from: move.from,
        to: move.to
      };
    }
  }

  return none;
}

// ------------------------------------------
// PUNTAJE Y FIN DE PARTIDA
// ------------------------------------------

function computeResults(room, finisherIndex) {
  const scoring = room.settings.scoring;
  const players = room.players;

  const best = key =>
    Math.max(0, ...players.map(p => p.stats[key]));

  const rows = players.map((p, i) => {
    const base = {
      progress: scoring
        ? Math.round(
            Math.min(p.progress, room.target) / room.target * SCORE.progressMax
          )
        : 0,
      combos: scoring ? p.stats.combos * SCORE.combo : 0,
      cards: scoring ? p.stats.cards * SCORE.card : 0,
      specials: scoring ? p.stats.specials * SCORE.special : 0
    };

    const bonus = { first: 0, combos: 0, cards: 0, specials: 0 };

    if (scoring) {
      if (i === finisherIndex) bonus.first = SCORE.bonusFirst;

      ['combos', 'cards', 'specials'].forEach(key => {
        if (p.stats[key] > 0 && p.stats[key] === best(key)) {
          bonus[key] = SCORE.bonusCategory;
        }
      });
    }

    const total = scoring
      ? Object.values(base).reduce((a, b) => a + b, 0) +
        Object.values(bonus).reduce((a, b) => a + b, 0)
      : p.progress;

    return {
      id: p.id,
      name: p.name,
      statue: p.statue,
      color: p.color,
      progress: p.progress,
      stats: { ...p.stats },
      base,
      bonus,
      total,
      finisher: i === finisherIndex
    };
  });

  return rows.sort(
    (a, b) => b.total - a.total || b.progress - a.progress
  );
}

// finisherIndex = quien llegó primero a la meta (-1 si nadie).
function endGame(room, finisherIndex) {
  room.phase = 'end';
  room.results = computeResults(room, finisherIndex);

  const top = room.results[0];

  room.winner = Math.max(
    0,
    room.players.findIndex(p => p.id === top.id)
  );
}

// ------------------------------------------
// ESTADO PÚBLICO
// ------------------------------------------

function publicDice(room) {
  const d = room.dice;
  if (!d) return null;

  const idx = id => room.players.findIndex(p => p.id === id);
  const final = d.groups.every(g => g.length === 1);

  const results = {};
  Object.entries(d.results).forEach(([id, value]) => {
    const i = idx(id);
    if (i >= 0) results[i] = value;
  });

  const values = {};
  Object.entries(d.values).forEach(([id, value]) => {
    const i = idx(id);
    if (i >= 0) values[i] = value;
  });

  return {
    round: d.round,
    stage: d.stage,
    pending: [...d.pending].map(idx).filter(i => i >= 0),
    results,
    values,
    groups: d.groups.map(g => g.map(idx).filter(i => i >= 0)),
    final,
    order: final ? d.groups.map(g => idx(g[0])) : null,
    powers:
      d.stage === 'powers'
        ? Object.fromEntries(
            room.players.map((p, i) => [i, p.powers[0] || null])
          )
        : null,
    deadline: d.deadline,
    serverNow: Date.now()
  };
}

// Los premios (poderes ganados) solo los ve quien los obtiene.
function sanitizeAction(action, index) {
  if (!action || action.player === index) return action;

  const hasPrivate =
    action.rewards?.length ||
    (action.effects || []).some(e => String(e).startsWith('PODER:'));

  const chainPrivate = (action.chain || []).some(
    ev => ev.reward?.length && ev.player !== index
  );

  if (!hasPrivate && !chainPrivate) return action;

  return {
    ...action,
    rewards: [],
    chain: (action.chain || []).map(ev =>
      ev.reward?.length && ev.player !== index ? { ...ev, reward: [] } : ev
    ),
    effects: (action.effects || []).filter(
      e => !String(e).startsWith('PODER:')
    )
  };
}

function publicState(room, index) {
  const me = room.players[index];

  return {
    type: 'state',
    code: room.code,
    token: me.token,
    phase: room.phase,
    host: me.id === room.hostId,
    me: index,
    turn: room.turn,
    direction: room.direction,
    top: room.top,
    hand: me.hand,
    drew: room.drew,
    winner: room.winner,
    laps: room.laps,
    target: room.target,
    turnCount: room.turnCount,
    event: room.event,
    eventTurns: room.eventTurns,
    lastAction: sanitizeAction(room.lastAction, index),
    notice: room.notice,
    cells: room.cells || [],
    size: room.phase === 'lobby' ? room.settings.size : room.size,
    handLimit: room.settings.handLimit,
    usedCells: [...(me.used || [])],
    settings: room.settings,
    results: room.results || null,
    lockMs: Math.max(0, (room.turnLockUntil || 0) - Date.now()),
    dice: publicDice(room),
    rules: PENDING,

    players: room.players.map((player, i) => ({
      id: player.id,
      name: player.name,
      progress: player.progress,
      position: player.position,
      lap: Math.floor(player.progress / (room.size || TRACK_SIZE)),
      cards: player.hand.length,
      online: online(player),
      host: player.id === room.hostId,
      blocked: player.skippedMark,
      // Cada jugador solo ve sus propios poderes.
      powers: i === index ? player.powers : [],
      powerCount: player.powers.length,
      statuses: player.statuses,
      shield: player.shield,
      statue: player.statue,
      color: player.color
    }))
  };
}

function broadcast(room) {
  room.players.forEach((player, index) => {
    send(player.ws, publicState(room, index));
  });
}

function fail(ws, message) {
  send(ws, { type: 'error', message });
}

function setNotice(room, kind, name) {
  room.noticeSeq = (room.noticeSeq || 0) + 1;
  room.notice = { seq: room.noticeSeq, kind, name };
}

// ------------------------------------------
// SALAS
// ------------------------------------------

function roomCode() {
  const chars = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789';
  let code;

  do {
    code = Array.from(
      { length: 4 },
      () => chars[Math.floor(Math.random() * chars.length)]
    ).join('');
  } while (rooms.has(code));

  return code;
}

function clearRoomTimers(room) {
  if (room.dice?.timer) clearTimeout(room.dice.timer);
  if (room.dice?.rollTimer) clearTimeout(room.dice.rollTimer);
  room.players.forEach(p => clearTimeout(p.dropTimer));
}

function destroyRoom(room) {
  clearRoomTimers(room);
  room.dice = null;
  rooms.delete(room.code);
  console.log(`[${room.code}] Sala eliminada.`);
}

function transferHost(room, excludingId = null) {
  const candidate =
    room.players.find(p => p.id !== excludingId && online(p)) ||
    room.players.find(p => p.id !== excludingId);

  if (!candidate) return;

  room.hostId = candidate.id;
  setNotice(room, 'host', candidate.name);
}

// Los temporizadores de reconexión no se tocan al iniciar la partida:
// solo se limpian los de dados.
function clearDiceTimers(room) {
  if (room.dice?.timer) clearTimeout(room.dice.timer);
  if (room.dice?.rollTimer) clearTimeout(room.dice.rollTimer);
}

// ------------------------------------------
// DADOS: ORDEN INICIAL
// ------------------------------------------

function startGame(room) {
  clearDiceTimers(room);

  room.deck = [];
  room.direction = 1;
  room.winner = null;
  room.lastAction = null;
  room.turnCount = 0;
  room.event = null;
  room.eventTurns = 0;
  room.lastEventId = null;
  room.top = null;
  room.drew = false;
  room.actionSeq = 0;
  room.size = room.settings.size;
  room.target = room.laps * room.size;
  room.cells = generateCells(room.settings);

  room.players.forEach(player => {
    player.hand = [];
    player.progress = 0;
    player.position = 0;
    player.powers = [];
    player.shield = false;
    player.skip = null;
    player.skippedMark = null;
    player.stats = { combos: 0, cards: 0, specials: 0 };
    player.statuses = {};
    player.size = room.size;
    player.used = new Set();
  });

  room.results = null;
  room.phase = 'dice';

  room.dice = {
    round: 1,
    stage: 'rolling',
    groups: [room.players.map(p => p.id)],
    pending: new Set(room.players.map(p => p.id)),
    results: {},
    values: {},
    deadline: Date.now() + DICE_TIMEOUT_MS,
    timer: null,
    rollTimer: null
  };

  armDiceTimeout(room);
}

function armDiceTimeout(room) {
  const d = room.dice;
  if (!d) return;

  clearTimeout(d.rollTimer);

  // Quien no tire a tiempo (o esté desconectado) tira automáticamente.
  d.rollTimer = setTimeout(() => {
    if (room.phase !== 'dice' || room.dice !== d || d.stage !== 'rolling') return;

    [...d.pending].forEach(id => rollDie(room, id));
    broadcast(room);
  }, DICE_TIMEOUT_MS);
}

function rollDie(room, playerId) {
  const d = room.dice;

  if (
    room.phase !== 'dice' ||
    !d ||
    d.stage !== 'rolling' ||
    !d.pending.has(playerId)
  ) {
    return;
  }

  const value = crypto.randomInt(1, 7);

  d.results[playerId] = value;
  d.values[playerId] = value;
  d.pending.delete(playerId);

  if (d.pending.size === 0) resolveDiceRound(room);
}

function resolveDiceRound(room) {
  const d = room.dice;
  if (!d || d.stage !== 'rolling') return;

  clearTimeout(d.rollTimer);

  const groups = [];

  for (const group of d.groups) {
    if (group.length === 1) {
      groups.push(group);
      continue;
    }

    const byValue = new Map();

    group.forEach(id => {
      const value = d.results[id] ?? 0;
      if (!byValue.has(value)) byValue.set(value, []);
      byValue.get(value).push(id);
    });

    [...byValue.keys()]
      .sort((a, b) => b - a)
      .forEach(value => groups.push(byValue.get(value)));
  }

  d.groups = groups;
  d.stage = 'reveal';

  const final = groups.every(g => g.length === 1);

  clearTimeout(d.timer);

  d.timer = setTimeout(
    () => afterDiceReveal(room),
    final ? DICE_REVEAL_MS : DICE_PAUSE_MS
  );
}

function afterDiceReveal(room) {
  const d = room.dice;
  if (!d || room.phase !== 'dice') return;

  const tied = d.groups.filter(g => g.length > 1);

  if (!tied.length) {
    startPowerReveal(room);
  } else {
    d.round++;
    d.results = {};
    d.pending = new Set(tied.flat());
    d.stage = 'rolling';
    d.deadline = Date.now() + DICE_TIMEOUT_MS;
    armDiceTimeout(room);
  }

  broadcast(room);
}

function assignPowers(room) {
  const ids = shuffle(Object.keys(POWERS));

  room.players.forEach((p, i) => {
    p.startPower = ids[i % ids.length];
    p.powers = [p.startPower];
  });
}

function startPowerReveal(room) {
  const d = room.dice;
  if (!d) return;

  assignPowers(room);

  d.stage = 'powers';

  clearTimeout(d.timer);
  d.timer = setTimeout(() => afterPowers(room), POWER_REVEAL_MS);
}

function afterPowers(room) {
  if (!room.dice || room.phase !== 'dice' || room.dice.stage !== 'powers') {
    return;
  }

  beginPlay(room);
  broadcast(room);
}

function removeFromDice(room, id) {
  const d = room.dice;
  if (!d) return;

  d.groups = d.groups
    .map(g => g.filter(x => x !== id))
    .filter(g => g.length);

  d.pending.delete(id);
  delete d.results[id];
  delete d.values[id];

  if (d.stage === 'rolling' && d.pending.size === 0 && d.groups.length) {
    resolveDiceRound(room);
  }
}

function beginPlay(room) {
  const d = room.dice;
  const order = d ? d.groups.flat() : room.players.map(p => p.id);

  clearDiceTimers(room);
  room.dice = null;

  // A partir de aquí el orden del arreglo ES el orden de los turnos.
  room.players.sort((a, b) => {
    const ia = order.indexOf(a.id);
    const ib = order.indexOf(b.id);
    return (ia < 0 ? 99 : ia) - (ib < 0 ? 99 : ib);
  });

  room.deck = makeDeck(room.settings);

  room.players.forEach(player => draw(room, player, 6));

  let top = room.deck.pop();

  while (!numeric(top)) {
    room.deck.unshift(top);
    top = room.deck.pop();
  }

  room.top = top;
  room.direction = 1;
  room.phase = 'play';
  room.turn = 0;
  settleTurn(room);

  // Mientras suena la animación de inicio nadie puede jugar.
  room.turnLockUntil = Date.now() + INTRO_MS;
}

// ------------------------------------------
// COMBINACIONES
// ------------------------------------------
// Cada combinación es independiente. check() devuelve null si no
// aplica, o { playable } con la carta que queda como superior.
// Para añadir Mico: pon enabled:true y escribe su check().

const sameValue = cards => cards.every(c => c.value === cards[0].value);

const firstFit = (cards, room) =>
  cards.find(card => fits(card, room.top, room));

function isConsecutive(cards) {
  if (cards.length < 3) return false;

  const asc = cards.every(
    (c, i) => i === 0 || c.value === cards[i - 1].value + 1
  );

  const desc = cards.every(
    (c, i) => i === 0 || c.value === cards[i - 1].value - 1
  );

  return asc || desc;
}

const COMBOS = [
  {
    type: 'uno',
    label: '¡Jugada de UNO!',
    check(cards, room) {
      if (cards.length !== 2 || !sameValue(cards)) return null;
      const playable = firstFit(cards, room);
      return playable ? { playable } : null;
    }
  },
  {
    type: 'desmoche',
    label: '¡Una jugada de desmoche!',
    check(cards, room) {
      if (cards.length !== 3 || !sameValue(cards)) return null;
      if (new Set(cards.map(c => c.color)).size < 2) return null;
      const playable = firstFit(cards, room);
      return playable ? { playable, variant: 'triplete' } : null;
    }
  },
  {
    type: 'ladder',
    label: '¡Escalera!',
    check(cards, room) {
      if (!isConsecutive(cards)) return null;

      if (
        PENDING.ladderSameColor === true &&
        new Set(cards.map(c => c.color)).size !== 1
      ) {
        return null;
      }

      if (PENDING.ladderMustFitTop && !firstFit(cards, room)) {
        return null;
      }

      const oneColor = new Set(cards.map(c => c.color)).size === 1;

      let variant = 'escalera';
      if (oneColor) variant = 'escalera-color';
      if (oneColor && cards.length === 6) variant = 'escalera-real';

      return { playable: cards[cards.length - 1], variant };
    }
  },
  {
    // PENDIENTE: regla de "joker" sin definir.
    type: 'joker',
    label: '¡Joker!',
    enabled: false,
    check() {
      return null;
    }
  },
  {
    // PENDIENTE: regla de "mico arriba y mico abajo" sin definir.
    type: 'mico',
    label: '¡Mico!',
    enabled: false,
    check() {
      return null;
    }
  },
  {
    type: 'streak',
    label: null, // depende del nombre del jugador
    check(cards, room) {
      if (cards.length < 2) return null;

      let previous = room.top;

      for (const card of cards) {
        if (!fits(card, previous, room)) return null;
        previous = card;
      }

      return { playable: cards[cards.length - 1] };
    }
  }
];

function detectCombo(cards, room) {
  const ban = bannedColor(room);

  if (ban !== null && cards.some(c => c.color === ban)) {
    return { error: 'No puedes jugar cartas del color prohibido.' };
  }

  if (cards.length === 1) {
    if (cards[0].value === 'W') {
      return { type: 'wild', playable: cards[0] };
    }

    if (isRare(cards[0])) {
      return { type: 'rare', playable: cards[0] };
    }

    return fits(cards[0], room.top, room)
      ? { type: 'play', playable: cards[0] }
      : { error: 'La carta no coincide con el color o valor de la mesa.' };
  }

  if (!cards.every(numeric)) {
    return { error: 'Las cartas especiales no se pueden combinar.' };
  }

  for (const combo of COMBOS) {
    if (combo.enabled === false) continue;

    const result = combo.check(cards, room);
    if (result) {
      return {
        type: combo.type,
        playable: result.playable,
        variant: result.variant || null
      };
    }
  }

  return {
    error:
      'Combinación no válida. Puedes jugar UNO (2 iguales), desmoche (3 iguales de 2 colores o más), escalera (3 o más consecutivas) o racha (cada carta coincide con la anterior).'
  };
}

function comboAnnouncement(type, player) {
  if (type === 'streak') {
    return `¡${player.name} está en una racha de colores!`;
  }

  // Triplete y escaleras pertenecen a la familia del desmoche.
  if (type === 'desmoche' || type === 'ladder') {
    return '¡Una jugada de desmoche!';
  }

  return COMBOS.find(c => c.type === type)?.label || null;
}

const CELL_TYPES = Object.keys(CELL_INFO);

// El cofre aparece dos veces para que las cartas raras salgan con algo de frecuencia.
const CELL_LAYOUT = [...CELL_TYPES, 'cache'];

// Reparte las casillas de evento al azar (nunca en salida, meta ni seguras).
function generateCells(settings = DEFAULT_SETTINGS) {
  const size = settings.size || TRACK_SIZE;
  const cells = Array(size).fill(null);

  const spots = shuffle(
    Array.from({ length: size }, (_, i) => i)
      .filter(i => i !== 0 && i !== size - 1 && i % 6 !== 0)
  );

  // Sin cartas raras permitidas, no hay cofres.
  const specials = settings.specials || DEFAULT_SETTINGS.specials;

  const layout = CELL_LAYOUT.filter(
    t => t !== 'cache' || specials.P2 + specials.P4 > 0
  );

  const count = Math.min(spots.length, Math.max(8, Math.round(size * 0.28)));

  for (let i = 0; i < count; i++) {
    cells[spots[i]] = layout[i % layout.length];
  }

  return cells;
}

// ------------------------------------------
// PREMIOS, PODERES Y RULETA
// ------------------------------------------

const VARIANT_LABELS = {
  triplete: 'TRIPLETE',
  escalera: 'ESCALERA',
  'escalera-color': 'ESCALERA DE COLOR',
  'escalera-real': 'ESCALERA REAL'
};

// Premio por combinación: poderes que ganas y casillas extra.
const REWARDS = {
  uno: { powers: 0, move: 0 },
  triplete: { powers: 1, move: 0 },
  escalera: { powers: 1, move: 0 },
  'escalera-color': { powers: 1, move: 3 },
  'escalera-real': { powers: 2, move: 6 },
  streak3: { powers: 1, move: 0 } // racha de 3 o más cartas
};

function rewardFor(type, variant, length) {
  if (variant && REWARDS[variant]) return REWARDS[variant];
  if (type === 'streak' && length >= 3) return REWARDS.streak3;
  if (REWARDS[type]) return REWARDS[type];
  return { powers: 0, move: 0 };
}

function grantPower(player) {
  if (player.powers.length >= MAX_POWERS) return null;

  const ids = Object.keys(POWERS);
  const id = ids[crypto.randomInt(0, ids.length)];

  player.powers.push(id);
  return id;
}

function leaderIndex(room, excluding = -1) {
  let best = -1;

  room.players.forEach((p, i) => {
    if (i === excluding || !online(p)) return;
    if (best < 0 || p.progress > room.players[best].progress) best = i;
  });

  return best;
}

// Hace retroceder a un jugador respetando su escudo.
function pushBack(room, victim, amount) {
  if (victim.statuses?.fortress > 0) {
    return { text: `${victim.name} está protegido por su Fortaleza.`, move: null };
  }

  if (victim.shield) {
    victim.shield = false;
    return { text: `${victim.name} frenó el golpe con su escudo.`, move: null };
  }

  const index = room.players.indexOf(victim);
  const m = retreat(victim, amount);

  return {
    text: `${victim.name} retrocede ${m.from - m.to} casillas.`,
    move: m.to !== m.from ? { player: index, from: m.from, to: m.to } : null
  };
}

function changeEvent(room, forcedId = null, long = false) {
  clearEvent(room);
  createEvent(room, forcedId, long);
}

// La ruleta tiene una casilla por evento y una casilla negra
// que hace girar de nuevo.
function wheelOptions() {
  const options = EVENTS.map(e => ({
    id: e.id,
    name: e.name,
    description: e.description
  }));

  options.splice(5, 0, {
    id: 'respin',
    name: 'Gira otra vez',
    description: 'La ruleta vuelve a girar.'
  });

  return options;
}

// ------------------------------------------
// JUGAR CARTAS
// ------------------------------------------

function spinWheel(room) {
  const options = wheelOptions();
  const spins = [];

  // Cada casilla negra vuelve a girar (máximo 4 giros seguidos).
  while (spins.length < 4) {
    const pick = crypto.randomInt(0, options.length);
    spins.push(pick);
    if (options[pick].id !== 'respin') break;
  }

  let last = spins[spins.length - 1];

  if (options[last].id === 'respin') {
    last = [0, 1, 2, 3, 4, 6, 7, 8, 9, 10][crypto.randomInt(0, 10)];
    spins.push(last);
  }

  const chosen = options[last];

  // Lo que sale de la ruleta dura el doble que un evento normal.
  changeEvent(room, chosen.id, true);

  return { options, spins, eventId: chosen.id, name: chosen.name };
}

// Efecto global de una casilla de evento.
function triggerCell(room, index, type) {
  const player = room.players[index];
  const active = room.players.filter(online);
  const info = CELL_INFO[type];
  const lines = [];
  const moves = [];
  const idxOf = p => room.players.indexOf(p);
  let roulette = null;
  let drawn = 0;

  if (type === 'storm') {
    active.forEach(p => {
      const r = pushBack(room, p, 3);
      lines.push(r.text);
      if (r.move) moves.push(r.move);
    });
  } else if (type === 'gift') {
    active.forEach(p => draw(room, p, 1));
    lines.push('Todos roban una carta.');
  } else if (type === 'tax') {
    active.forEach(p => {
      if (p.hand.length) {
        p.hand.splice(crypto.randomInt(0, p.hand.length), 1);
      }
    });
    lines.push('Todos pierden una carta.');
  } else if (type === 'magnet') {
    const min = Math.min(...active.map(p => p.progress));
    const max = Math.max(...active.map(p => p.progress));

    if (min !== max) {
      active
        .filter(p => p.progress === min)
        .forEach(p => {
          const m = advance(p, 4, room.target);
          moves.push({ player: idxOf(p), from: m.from, to: m.to });
          lines.push(`${p.name} avanza 4 casillas.`);
        });
    } else {
      lines.push('Todos van parejos: el imán no hace nada.');
    }
  } else if (type === 'whirl') {
    // Rotan las posiciones dentro de la vuelta; nadie pierde ni gana vueltas.
    if (active.length > 1) {
      const positions = active.map(p => p.progress % p.size);
      const laps = active.map(p => Math.floor(p.progress / p.size));

      active.forEach((p, i) => {
        const from = p.progress;
        const pos = positions[(i + active.length - 1) % active.length];

        p.progress = laps[i] * p.size + pos;
        p.position = pos;

        if (p.progress !== from) {
          moves.push({ player: idxOf(p), from, to: p.progress });
        }
      });

      lines.push('Las posiciones rotaron entre los jugadores.');
    }
  } else if (type === 'reverse') {
    room.direction *= -1;
    lines.push('El sentido de los turnos se invirtió.');
  } else if (type === 'bounty') {
    const id = grantPower(player);

    active.forEach(p => {
      if (p !== player) draw(room, p, 1);
    });

    lines.push(
      id
        ? `${player.name} gana un poder y los demás roban una carta.`
        : 'Los demás roban una carta.'
    );
  } else if (type === 'cache') {
    drawn = drawRare(room, player, 2);
    lines.push(
      drawn
        ? `${player.name} saca ${drawn} cartas raras.`
        : player.hand.length >= handCap(room)
          ? `${player.name} tiene la mano llena.`
          : 'No hay cartas raras disponibles.'
    );
  } else if (type === 'roulette') {
    roulette = spinWheel(room);
    lines.push(`Evento: ${roulette.name}.`);
  }

  return {
    cellEvent: {
      type,
      name: info.name,
      description: info.description,
      cell: player.position,
      lines,
      drawn
    },
    moves,
    roulette
  };
}

// Al terminar un movimiento: capturas y casillas de evento. Las casillas
// donde ya caíste esta vuelta no vuelven a activarse para ti.
const MAX_CHAIN = 8;

function finishEvent(ev) {
  ev.ms =
    (CHAIN_MS[ev.kind] || 0) +
    movesMs(ev.moves) +
    (ev.roulette ? rouletteMs(ev.roulette.spins.length) : 0);

  return ev;
}

function processLanding(room, index, chain, depth = 0) {
  if (chain.length >= MAX_CHAIN || depth > 2) return;

  const player = room.players[index];

  if (!player || player.progress <= 0 || player.progress >= room.target) {
    return;
  }

  const pos = player.position;

  const cap = captureAt(room, index, pos);

  if (cap.message) {
    const gain = cap.hit ? grantPower(player) : null;

    chain.push(
      finishEvent({
        kind: 'capture',
        player: index,
        victim: cap.victim ?? null,
        hit: cap.hit,
        message: cap.message,
        moves: cap.hit
          ? [{ player: cap.victim, from: cap.from, to: cap.to }]
          : [],
        reward: gain ? [gain] : []
      })
    );

    if (cap.hit) processLanding(room, cap.victim, chain, depth + 1);
  }

  const type = room.cells?.[pos];

  if (!type || chain.length >= MAX_CHAIN) return;

  if (player.used.has(pos)) {
    chain.push(
      finishEvent({
        kind: 'used',
        player: index,
        cell: pos,
        type,
        name: CELL_INFO[type].name
      })
    );

    return;
  }

  player.used.add(pos);

  const res = triggerCell(room, index, type);

  chain.push(
    finishEvent({
      kind: 'cell',
      player: index,
      ...res.cellEvent,
      moves: res.moves,
      roulette: res.roulette
        ? {
            options: res.roulette.options,
            spins: res.roulette.spins,
            eventId: res.roulette.eventId
          }
        : null
    })
  );

  res.moves.forEach(m => processLanding(room, m.player, chain, depth + 1));
}

// Pasos de movimiento, uno por carta jugada.
function buildSteps(cards, amounts, moved) {
  const steps = [];
  let current = moved.from;
  let remaining = moved.to - moved.from;

  cards.forEach((card, i) => {
    const take = Math.max(0, Math.min(amounts[i], remaining));

    steps.push({
      card: { id: card.id, color: card.color, value: card.value },
      amount: take,
      from: current,
      to: current + take
    });

    current += take;
    remaining -= take;
  });

  if (remaining > 0) {
    steps.push({
      label: 'bonus',
      amount: remaining,
      from: current,
      to: current + remaining
    });
  }

  return steps;
}

// Saca cartas raras: 70 % de +2 y 30 % de +4.
function drawRare(room, player, amount = 1) {
  const specials = room.settings?.specials || DEFAULT_SETTINGS.specials;

  const w2 = Math.max(0, Number(specials.P2) || 0);
  const w4 = Math.max(0, Number(specials.P4) || 0);
  const total = w2 + w4;

  if (total <= 0) return 0;

  let drawn = 0;

  for (let i = 0; i < amount; i++) {
    if (player.hand.length >= handCap(room)) break;

    const pick =
      Math.random() * total < w2 ? 'P2' : 'P4';

    player.hand.push({
      id: nextCardId++,
      color: 4,
      value: pick
    });

    drawn++;
  }

  return drawn;
}

// +2 / +4: quien la juega recibe esas cartas. No cambia la carta de la mesa.
function playRare(room, index, card) {
  const player = room.players[index];
  const amount = Number(String(card.value).slice(1));

  player.hand = player.hand.filter(c => c.id !== card.id);
  player.stats.cards++;
  player.stats.specials++;
  draw(room, player, amount);

  room.actionSeq = (room.actionSeq || 0) + 1;

  room.lastAction = {
    seq: room.actionSeq,
    player: index,
    name: player.name,
    cards: [card],
    from: player.progress,
    to: player.progress,
    movement: 0,
    effects: [`+${amount} CARTAS`],
    message: null,
    announcement: `¡${player.name} se lleva ${amount} cartas más!`,
    type: 'rare',
    drawn: amount,
    skipped: []
  };

  finishTurn(room, index);
}

function playWild(room, index, card) {
  const player = room.players[index];

  player.hand = player.hand.filter(c => c.id !== card.id);

  player.stats.cards++;
  player.stats.specials++;

  const wheel = spinWheel(room);

  const effects = [`RULETA: ${wheel.name.toUpperCase()}`];

  if (player.hand.length === 0) effects.push('MANO VACÍA');

  room.actionSeq = (room.actionSeq || 0) + 1;

  room.lastAction = {
    seq: room.actionSeq,
    player: index,
    name: player.name,
    cards: [card],
    from: player.progress,
    to: player.progress,
    movement: 0,
    effects,
    message: `Evento: ${wheel.name}.`,
    announcement: '¡Ruleta de Rounder!',
    type: 'wild',
    roulette: {
      options: wheel.options,
      spins: wheel.spins,
      eventId: wheel.eventId
    },
    skipped: []
  };

  finishTurn(room, index);
}

function playCards(room, index, ids) {
  const player = room.players[index];

  if (room.phase !== 'play' || room.turn !== index) return;
  if (isLocked(room)) return fail(player.ws, 'La partida está por empezar.');

  if (
    !Array.isArray(ids) ||
    ids.length < 1 ||
    ids.length > Math.min(12, player.hand.length) ||
    !ids.every(Number.isInteger) ||
    new Set(ids).size !== ids.length
  ) {
    return;
  }

  const cards = ids.map(id =>
    player.hand.find(card => card.id === id)
  );

  if (cards.includes(undefined)) return;

  const combo = detectCombo(cards, room);

  if (combo.error) return fail(player.ws, combo.error);

  if (combo.type === 'wild') return playWild(room, index, cards[0]);
  if (combo.type === 'rare') return playRare(room, index, cards[0]);

  const playType = combo.type;
  const variant = combo.variant || null;

  player.stats.cards += cards.length;
  player.stats.specials += cards.filter(c => !numeric(c)).length;

  if (['uno', 'desmoche', 'ladder', 'streak'].includes(playType)) {
    player.stats.combos++;
  }
  const playable = combo.playable;
  const previousTop = room.top;

  const exactDouble =
    playType === 'play' &&
    numeric(playable) &&
    playable.color === previousTop.color &&
    playable.value === previousTop.value;

  player.hand = player.hand.filter(card => !ids.includes(card.id));
  room.top = playable;

  const baseAmounts = cards.map(amountOf);
  let movement = baseAmounts.reduce((a, b) => a + b, 0);

  if (cards.some(numeric)) {
    if (room.event?.kind === 'bonus') movement += 1;
    if (room.event?.kind === 'sprint') movement += 2;
    if (room.event?.kind === 'headwind') movement = Math.max(1, movement - 1);
  }

  if (player.statuses.turbo > 0 && cards.some(numeric)) {
    movement += 2;
    player.statuses.turbo--;
    if (!player.statuses.turbo) delete player.statuses.turbo;
  }

  // Freno: tu próxima jugada con números avanza 2 casillas menos.
  if (player.statuses.slow > 0 && cards.some(numeric)) {
    movement = Math.max(1, movement - 2);
    delete player.statuses.slow;
  }

  const reward = rewardFor(playType, variant, cards.length);

  movement += reward.move;

  const moved = advance(player, movement, room.target);
  const steps = buildSteps(cards, baseAmounts, moved);
  const effects = [];

  const typeEffects = {
    uno: 'UNO',
    desmoche: `DESMOCHE x${cards.length}`,
    ladder: `ESCALERA x${cards.length}`,
    streak: `RACHA x${cards.length}`
  };

  if (variant) effects.push(VARIANT_LABELS[variant]);
  else if (typeEffects[playType]) effects.push(typeEffects[playType]);

  if (moved.laps > 0) {
    effects.push(
      moved.laps > 1 ? `+${moved.laps} VUELTAS` : 'VUELTA COMPLETADA'
    );
  }

  // Premios: poderes por combinación y por captura.
  const gained = [];

  for (let i = 0; i < reward.powers; i++) {
    const id = grantPower(player);
    if (id) gained.push(id);
  }

  gained.forEach(id =>
    effects.push(`PODER: ${POWERS[id].name.toUpperCase()}`)
  );

  // ---- Cartas especiales (solo se juegan solas) ----
  let victim = null;
  let reversed = false;
  let lostByVictim = 0;
  let selfDraw = 0;
  let swapped = false;

  if (playable.value === 'S') {
    victim = nextOnline(room, index, 1);
    if (victim !== index) room.players[victim].skip = 'S';
    effects.push('SALTO');
  }

  if (playable.value === 'R') {
    room.direction *= -1;
    reversed = true;

    // En partidas de dos, la reversa devuelve el turno a quien la jugó.
    if (onlineCount(room) === 2) {
      victim = nextOnline(room, index, 1);
      room.players[victim].skip = 'R';
    }

    effects.push('REVERSA');
  }

  // -2, -4, -6: el siguiente pierde esa cantidad de cartas de su mano
  // (solo las que tenga).
  const loss = /^M(\d)$/.exec(String(playable.value));

  if (loss) {
    victim = nextOnline(room, index, 1);

    if (victim !== index) {
      const target = room.players[victim];
      const amount = Math.min(Number(loss[1]), target.hand.length);

      for (let i = 0; i < amount; i++) {
        target.hand.splice(crypto.randomInt(0, target.hand.length), 1);
      }

      lostByVictim = amount;

      if (target.hand.length === 0) {
        effects.push(`MANO VACÍA: ${target.name}`);
      }
    }

    effects.push(`-${loss[1]} CARTAS`);
  }

  // Trueque: intercambias una carta al azar con el siguiente jugador.
  if (playable.value === 'X') {
    victim = nextOnline(room, index, 1);

    if (victim !== index) {
      const other = room.players[victim];

      if (player.hand.length && other.hand.length) {
        const mine = player.hand.splice(
          crypto.randomInt(0, player.hand.length), 1
        )[0];

        const theirs = other.hand.splice(
          crypto.randomInt(0, other.hand.length), 1
        )[0];

        player.hand.push(theirs);
        other.hand.push(mine);
        swapped = true;
      }
    }

    effects.push('TRUEQUE');
  }

  // Freno: la próxima jugada con números del siguiente avanza 2 menos.
  if (playable.value === 'F') {
    victim = nextOnline(room, index, 1);

    if (victim !== index) {
      room.players[victim].statuses.slow = 1;
    }

    effects.push('FRENO');
  }

  // Ahorro: robas una carta (avanza 3).
  if (playable.value === 'K') {
    selfDraw = draw(room, player, 1);
    effects.push('AHORRO');
  }

  if (room.event?.kind === 'draw') {
    draw(room, player, cards.length);
    effects.push(`EVENTO +${cards.length}`);
  }

  // Capturas y casillas de evento: ocurren cuando termina el movimiento.
  const chain = [];

  processLanding(room, index, chain);

  chain.forEach(ev => {
    if (ev.kind === 'capture' && ev.hit) effects.push('CAPTURA');
    if (ev.kind === 'cell') effects.push(`CASILLA: ${ev.name.toUpperCase()}`);

    if (ev.reward?.length && ev.player === index) {
      ev.reward.forEach(id => {
        gained.push(id);
        effects.push(`PODER: ${POWERS[id].name.toUpperCase()}`);
      });
    }
  });

  let announcement = comboAnnouncement(playType, player);

  if (playable.value === 'R') announcement = '¡Reversa!';
  else if (playable.value === 'S') announcement = '¡Salto!';
  else if (loss) announcement = `¡Menos ${loss[1]} cartas!`;
  else if (playable.value === 'X') announcement = '¡Trueque!';
  else if (playable.value === 'F') announcement = '¡Freno!';
  else if (playable.value === 'K') announcement = '¡Ahorro!';

  if (exactDouble) effects.push('DOBLE TURNO');

  // Mano vacía: se queda así hasta su turno, y entonces debe robar.
  if (player.hand.length === 0) {
    effects.push('MANO VACÍA');
    if (!announcement) announcement = '¡Mano vacía!';
  }

  room.actionSeq = (room.actionSeq || 0) + 1;

  room.lastAction = {
    seq: room.actionSeq,
    player: index,
    name: player.name,
    cards,
    from: moved.from,
    to: player.progress,
    movement,
    effects,
    message: null,
    announcement,
    announcementSub: variant ? VARIANT_LABELS[variant] : null,
    variant,
    rewards: gained,
    bonusMove: reward.move,
    steps,
    moveMs: movementMs(steps),
    chain,
    selfDraw,
    swapped,
    type: playType,
    victim,
    victimLoses: lostByVictim,
    reversed,
    skipped: []
  };

  const winnerIndex =
    player.progress >= room.target
      ? index
      : room.players.findIndex(p => p.progress >= room.target);

  if (winnerIndex >= 0) {
    endGame(room, winnerIndex);
    return;
  }

  if (exactDouble) {
    room.drew = false;
  } else {
    finishTurn(room, index);
  }
}

// ------------------------------------------
// ROBAR Y PASAR
// ------------------------------------------

function drawOrPass(room, index) {
  const player = room.players[index];

  if (room.phase !== 'play' || room.turn !== index) return;
  if (isLocked(room)) return fail(player.ws, 'La partida está por empezar.');

  room.actionSeq = (room.actionSeq || 0) + 1;

  if (room.drew) {
    room.lastAction = {
      seq: room.actionSeq,
      player: index,
      name: player.name,
      type: 'pass',
      effects: ['PASA'],
      message: null,
      skipped: []
    };

    finishTurn(room, index);
    return;
  }

  const got = draw(room, player, 1);
  const drawn = got ? player.hand[player.hand.length - 1] : null;

  room.lastAction = {
    seq: room.actionSeq,
    player: index,
    name: player.name,
    type: 'draw',
    drawn: got,
    effects: got ? ['ROBA 1'] : ['MANO LLENA'],
    message: null,
    skipped: []
  };

  if (drawn && fits(drawn, room.top, room)) {
    room.drew = true;
  } else {
    finishTurn(room, index);
  }
}

// ------------------------------------------
// PODERES
// ------------------------------------------

function usePower(room, index, powerId) {
  const player = room.players[index];

  if (room.phase !== 'play' || room.turn !== index) {
    return fail(player.ws, 'No es tu turno.');
  }

  if (isLocked(room)) {
    return fail(player.ws, 'La partida está por empezar.');
  }

  if (room.event?.kind === 'blackout') {
    return fail(player.ws, 'Los poderes están desactivados por el evento Apagón.');
  }

  const id =
    Object.hasOwn(POWERS, powerId) && player.powers.includes(powerId)
      ? powerId
      : player.powers[0];

  if (!id) {
    return fail(player.ws, 'No tienes poderes disponibles.');
  }

  let message = '';
  const steps = [];
  const chain = [];

  const moveStep = (label, amount) => {
    const m = advance(player, amount, room.target);
    steps.push({ label, amount: m.to - m.from, from: m.from, to: m.to });
  };

  if (id === 'sprint') {
    moveStep('Impulso', 3);
    message = 'Impulso: avanzaste 3 casillas.';
  } else if (id === 'shield') {
    player.shield = true;
    message = 'Escudo activado.';
  } else if (id === 'swap') {
    const ahead = room.players
      .filter((p, i) => i !== index && online(p) && p.progress > player.progress)
      .sort((x, y) => x.progress - y.progress)[0];

    if (!ahead) {
      return fail(player.ws, 'Vas en cabeza: no hay nadie delante.');
    }

    const gain = Math.min(10, ahead.progress - player.progress);

    moveStep('Atajo', gain);

    message = `Atajo: avanzas ${gain} casillas hacia ${ahead.name}.`;
  } else if (id === 'fortune') {
    draw(room, player, 2);
    moveStep('Fortuna', 1);
    message = 'Fortuna: robaste 2 cartas y avanzaste 1 casilla.';
  } else if (id === 'rewind') {
    const leader = leaderIndex(room, index);

    if (leader < 0) {
      return fail(player.ws, 'No hay otro jugador disponible.');
    }

    const result = pushBack(room, room.players[leader], 6);

    message = result.text;

    chain.push(
      finishEvent({
        kind: 'retreat',
        player: index,
        victim: leader,
        message: result.text,
        moves: result.move ? [result.move] : []
      })
    );

    processLanding(room, leader, chain, 1);
  } else if (id === 'harvest') {
    player.statuses.harvest = 5;
    message = 'Cosecha: robarás 2 cartas al inicio de tus próximos 5 turnos.';
  } else if (id === 'turbo') {
    player.statuses.turbo = 3;
    message = 'Turbo: tus próximas 3 jugadas con números avanzan 2 más.';
  } else if (id === 'fortress') {
    player.statuses.fortress = 4;
    message = 'Fortaleza: 4 turnos sin capturas ni retrocesos.';
  } else if (id === 'shift') {
    changeEvent(room);
    message = `Nuevo evento: ${room.event.name}.`;
  }

  player.powers.splice(player.powers.indexOf(id), 1);

  if (steps.length) processLanding(room, index, chain);

  room.actionSeq = (room.actionSeq || 0) + 1;

  room.lastAction = {
    seq: room.actionSeq,
    player: index,
    name: player.name,
    type: 'power',
    effects: [POWERS[id].name.toUpperCase()],
    message,
    steps,
    moveMs: movementMs(steps),
    chain,
    skipped: []
  };

  if (player.progress >= room.target) {
    endGame(room, index);
    return;
  }

  finishTurn(room, index);
}

// ------------------------------------------
// DESCONEXIÓN, REGRESO Y ABANDONO
// ------------------------------------------

// Cierre de socket: el jugador conserva su plaza durante RECONNECT_MS.
function handleClose(ws) {
  const room = ws.room;
  if (!room) return;

  ws.room = null;

  const index = indexOf(room, ws);
  if (index === -1) return;

  const player = room.players[index];

  player.ws = null;
  clearTimeout(player.dropTimer);

  player.dropTimer = setTimeout(
    () => removePlayer(room, player.id),
    RECONNECT_MS
  );

  console.log(`[${room.code}] ${player.name} se desconectó (espera ${RECONNECT_MS / 1000}s).`);

  setNotice(room, 'offline', player.name);

  if (room.hostId === player.id) {
    transferHost(room, player.id);
  }

  // Si era su turno, la partida continúa sin esperarlo.
  if (room.phase === 'play' && room.turn === index) {
    room.actionSeq = (room.actionSeq || 0) + 1;

    room.lastAction = {
      seq: room.actionSeq,
      player: index,
      name: player.name,
      type: 'offline',
      effects: ['DESCONECTADO'],
      message: null,
      skipped: []
    };

    finishTurn(room, index);
  }

  broadcast(room);
}

// Retiro definitivo (abandono voluntario o fin de la espera).
function removePlayer(room, id) {
  if (!rooms.has(room.code)) return;

  const idx = room.players.findIndex(p => p.id === id);
  if (idx === -1) return;

  const leaving = room.players[idx];

  clearTimeout(leaving.dropTimer);

  if (leaving.ws) {
    leaving.ws.room = null;
  }

  const wasTurn = room.phase === 'play' && room.turn === idx;
  const n = room.players.length;

  // Quién sigue en el turno, calculado antes de quitarlo.
  let nextId = null;

  if (wasTurn) {
    for (let k = 1; k < n; k++) {
      const q = room.players[(((idx + room.direction * k) % n) + n) % n];

      if (q.id !== id && online(q)) {
        nextId = q.id;
        break;
      }
    }
  }

  const turnId =
    room.phase === 'play' && !wasTurn
      ? room.players[room.turn]?.id
      : null;

  const winnerId =
    room.winner !== null && room.winner !== undefined
      ? room.players[room.winner]?.id
      : null;

  room.players.splice(idx, 1);

  console.log(`[${room.code}] ${leaving.name} salió definitivamente.`);

  if (!room.players.length) {
    destroyRoom(room);
    return;
  }

  setNotice(room, 'left', leaving.name);

  if (room.hostId === id) transferHost(room, id);

  if (room.phase === 'dice') {
    removeFromDice(room, id);
  }

  if (winnerId) {
    const w = room.players.findIndex(p => p.id === winnerId);
    room.winner = w >= 0 ? w : Math.max(0, room.players.findIndex(online));
  } else if (room.phase === 'end') {
    room.winner = Math.max(0, room.players.findIndex(online));
  }

  if (room.phase === 'play') {
    if (room.players.length < 2) {
      endGame(room, -1);
    } else if (wasTurn) {
      const ni = nextId
        ? room.players.findIndex(p => p.id === nextId)
        : -1;

      room.turn = ni >= 0 ? ni : 0;

      const omitted = settleTurn(room);

      room.actionSeq = (room.actionSeq || 0) + 1;

      room.lastAction = {
        seq: room.actionSeq,
        player: room.turn,
        name: leaving.name,
        type: 'left',
        effects: ['ABANDONÓ'],
        message: null,
        skipped: omitted
      };
    } else {
      const t = room.players.findIndex(p => p.id === turnId);
      room.turn = t >= 0 ? t : 0;
    }
  } else if (room.phase === 'dice' && room.players.length < 2) {
    clearDiceTimers(room);
    room.dice = null;
    room.phase = 'lobby';
  }

  broadcast(room);
}

function resumeSession(ws, msg) {
  const room = rooms.get(String(msg.code || '').toUpperCase());

  const player =
    room &&
    typeof msg.token === 'string' &&
    room.players.find(p => safeEqual(p.token, msg.token));

  if (!room || !player) {
    return send(ws, {
      type: 'resumeFailed',
      message: 'La sesión ya no está disponible.'
    });
  }

  if (online(player)) {
    return send(ws, {
      type: 'resumeFailed',
      message: 'Esa sesión ya está abierta en otra conexión.'
    });
  }

  clearTimeout(player.dropTimer);

  player.ws = ws;
  player.lastSeq = 0;
  ws.room = room;

  setNotice(room, 'back', player.name);

  console.log(`[${room.code}] ${player.name} volvió.`);

  broadcast(room);
}

// ------------------------------------------
// SERVIDOR HTTP (con soporte de Range para el audio)
// ------------------------------------------

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.js': 'text/javascript; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.png': 'image/png',
  '.jpg': 'image/jpeg',
  '.jpeg': 'image/jpeg',
  '.ogg': 'audio/ogg',
  '.mp3': 'audio/mpeg',
  '.wav': 'audio/wav'
};

const server = http.createServer((req, res) => {
  let pathname;

  try {
    pathname = decodeURIComponent((req.url || '/').split('?')[0]);
  } catch {
    res.writeHead(400);
    return res.end('Solicitud inválida');
  }

  const relative =
    pathname === '/' ? 'index.html' : pathname.replace(/^\/+/, '');

  const base = path.resolve(__dirname, 'public');
  const file = path.resolve(base, relative);

  if (!file.startsWith(base + path.sep)) {
    res.writeHead(403);
    return res.end('Forbidden');
  }

  fs.stat(file, (err, stat) => {
    if (err || !stat.isFile()) {
      res.writeHead(404, { 'Content-Type': 'text/plain; charset=utf-8' });
      return res.end('Archivo no encontrado.');
    }

    const ext = path.extname(file).toLowerCase();

    const headers = {
      'Content-Type': MIME[ext] || 'application/octet-stream',
      'Accept-Ranges': 'bytes',
      'Cache-Control': ext === '.html' ? 'no-cache' : 'public, max-age=3600'
    };

    const range = req.headers.range;

    // Sin Range el navegador no puede reiniciar ni repetir un MP3 largo.
    if (range) {
      const match = /^bytes=(\d*)-(\d*)$/.exec(range);

      let start = match && match[1] !== '' ? Number(match[1]) : NaN;
      let end = match && match[2] !== '' ? Number(match[2]) : NaN;

      if (match && Number.isNaN(start) && !Number.isNaN(end)) {
        start = Math.max(0, stat.size - end);
        end = stat.size - 1;
      } else if (match && Number.isNaN(end)) {
        end = stat.size - 1;
      }

      if (!match || Number.isNaN(start) || start > end || start >= stat.size) {
        res.writeHead(416, { 'Content-Range': `bytes */${stat.size}` });
        return res.end();
      }

      end = Math.min(end, stat.size - 1);

      res.writeHead(206, {
        ...headers,
        'Content-Range': `bytes ${start}-${end}/${stat.size}`,
        'Content-Length': end - start + 1
      });

      return fs.createReadStream(file, { start, end }).pipe(res);
    }

    res.writeHead(200, { ...headers, 'Content-Length': stat.size });
    fs.createReadStream(file).pipe(res);
  });
});

// ------------------------------------------
// WEBSOCKET
// ------------------------------------------

const wss = new WebSocketServer({ server, maxPayload: 4096 });

function profileFrom(msg) {
  const name =
    String(msg.name || 'Jugador').trim().slice(0, 14) || 'Jugador';

  const statue = Math.max(0, Math.min(9, Math.floor(Number(msg.statue)) || 0));

  const colorNumber = Number(msg.color);

  const color = Number.isInteger(colorNumber)
    ? Math.max(0, Math.min(7, colorNumber))
    : 0;

  const power = Object.hasOwn(POWERS, msg.power) ? msg.power : 'sprint';

  return { name, statue, color, power };
}

wss.on('connection', ws => {
  ws.room = null;
  ws.windowStart = Date.now();
  ws.windowCount = 0;

  ws.on('message', raw => {
    // Límite sencillo contra ráfagas de mensajes.
    const now = Date.now();

    if (now - ws.windowStart > 1000) {
      ws.windowStart = now;
      ws.windowCount = 0;
    }

    if (++ws.windowCount > 25) return;

    let msg;

    try {
      msg = JSON.parse(raw.toString());
    } catch {
      return fail(ws, 'Mensaje inválido.');
    }

    if (!msg || typeof msg !== 'object') return;

    if (msg.type === 'resume') {
      if (ws.room) return;
      return resumeSession(ws, msg);
    }

    if (msg.type === 'create') {
      if (ws.room) return fail(ws, 'Ya estás en una sala.');

      const code = roomCode();
      const laps = Math.max(1, Math.min(MAX_LAPS, Number(msg.laps) || 2));
      const player = newPlayer(ws, profileFrom(msg));

      const room = {
        code,
        phase: 'lobby',
        players: [player],
        hostId: player.id,
        direction: 1,
        deck: [],
        top: null,
        laps,
        target: laps * DEFAULT_SETTINGS.size,
        turn: 0,
        drew: false,
        turnCount: 0,
        event: null,
        eventTurns: 0,
        lastEventId: null,
        winner: null,
        lastAction: null,
        actionSeq: 0,
        notice: null,
        noticeSeq: 0,
        dice: null,
        cells: [],
        results: null,
        turnLockUntil: 0,
        settings: structuredClone(DEFAULT_SETTINGS)
      };

      rooms.set(code, room);
      ws.room = room;

      broadcast(room);
      return;
    }

    if (msg.type === 'join') {
      if (ws.room) return fail(ws, 'Ya estás en una sala.');

      const room = rooms.get(String(msg.code || '').toUpperCase());

      if (!room) return fail(ws, 'No existe esa sala.');
      if (room.phase !== 'lobby') return fail(ws, 'La partida ya comenzó.');
      if (room.players.length >= MAX_PLAYERS) return fail(ws, 'La sala está llena.');

      room.players.push(newPlayer(ws, profileFrom(msg)));
      ws.room = room;

      broadcast(room);
      return;
    }

    const room = ws.room;
    const index = room ? indexOf(room, ws) : -1;

    if (!room || index === -1) return;

    const player = room.players[index];

    // Ignorar mensajes repetidos o reenviados.
    if (Number.isInteger(msg.seq)) {
      if (msg.seq <= player.lastSeq) return;
      player.lastSeq = msg.seq;
    }

    const isHost = player.id === room.hostId;

    if (msg.type === 'leave') {
      removePlayer(room, player.id);
      return;
    }

    if (msg.type === 'start' && isHost && room.phase === 'lobby') {
      if (onlineCount(room) < 2) {
        return fail(ws, 'Se necesitan al menos 2 jugadores conectados.');
      }

      startGame(room);
    } else if (msg.type === 'setLaps' && isHost && room.phase === 'lobby') {
      room.laps = Math.max(1, Math.min(MAX_LAPS, Number(msg.laps) || 2));
      room.target = room.laps * room.settings.size;
    } else if (msg.type === 'setSettings' && isHost && room.phase === 'lobby') {
      room.settings = sanitizeSettings(msg, room.settings);
      room.target = room.laps * room.settings.size;
    } else if (msg.type === 'roll') {
      rollDie(room, player.id);
    } else if (msg.type === 'play') {
      playCards(room, index, msg.ids);
    } else if (msg.type === 'draw') {
      drawOrPass(room, index);
    } else if (msg.type === 'power') {
      usePower(room, index, msg.power);
    } else if (msg.type === 'again' && isHost && room.phase === 'end') {
      startGame(room);
    }

    if (rooms.has(room.code)) broadcast(room);
  });

  ws.on('close', () => handleClose(ws));
  ws.on('error', () => {});
});

server.listen(PORT, () => {
  console.log(`ROUNDER listo en http://localhost:${PORT}`);
});