# ROUNDER

Juego multijugador que mezcla Desmoche, UNO y parchís, construido con Node.js, WebSocket y HTML/CSS/JavaScript.

## Requisitos
- Node.js 18 o superior
- npm

## Ejecutar localmente
1. Extrae el proyecto.
2. Abre una terminal dentro de la carpeta `rounder`.
3. Ejecuta `npm install`.
4. Ejecuta `npm start`.
5. Abre http://localhost:3000.

Para probar multijugador, abre la dirección en dos navegadores o una ventana normal y otra de incógnito.

## Despliegue en Render
- Sube todo el contenido del proyecto a GitHub.
- En Render crea un Web Service conectado al repositorio.
- Build Command: `npm install`
- Start Command: `npm start`
- El archivo `render.yaml` incluye la configuración base.

## Reglas incluidas en esta versión
- 2 a 4 jugadores.
- 1 a 4 vueltas (2 por defecto).
- Cartas numéricas y especiales.
- Combinaciones: UNO (2 iguales), desmoche (3 iguales, 2+ colores), escalera (3+ consecutivas) y racha.
- Orden de turnos con dados al empezar; reconexión de 30 s con token de sesión.
- Pendiente de definir: color en la escalera (PENDING en server.js) y Mico.
- Poderes: Impulso, Escudo, Intercambio y Fortuna.
- Eventos aleatorios temporales.
- Música: menu.mp3 y game.mp3 en bucle, victory.mp3 una vez; efectos con Web Audio API.

## Notas
- Las salas viven en memoria. Si el servidor se reinicia, las partidas se pierden.
- En alojamiento gratuito, el servidor puede suspenderse por inactividad.
- Esta es una primera versión funcional de la renovación. Conviene probar las reglas con varias partidas y ajustar el balance.