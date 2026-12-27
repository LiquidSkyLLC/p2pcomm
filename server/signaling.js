import { WebSocketServer } from "ws";

const PORT = process.env.PORT || 8080;
const wss = new WebSocketServer({ port: PORT });
const clients = new Map();

wss.on("connection", (ws) => {
  let userEmail = null;

  ws.on("message", (raw) => {
    try {
      const msg = JSON.parse(raw.toString());
      if (msg.type === "register" && msg.email) {
        userEmail = msg.email.toLowerCase();
        clients.set(userEmail, ws);
        console.log("Registered:", userEmail);
        return;
      }
      if (msg.to) {
        const target = clients.get(msg.to.toLowerCase());
        if (target && target.readyState === 1) {
          target.send(JSON.stringify(msg));
        }
      }
    } catch (err) {
      console.error("Invalid message:", err.message);
    }
  });

  ws.on("close", () => {
    if (userEmail && clients.get(userEmail) === ws) {
      clients.delete(userEmail);
      console.log("Disconnected:", userEmail);
    }
  });
});

console.log(`Signaling server listening on ws://0.0.0.0:${PORT}`);
