import { WebSocketServer } from "ws";

const wss = new WebSocketServer({ port: 8080, host: "0.0.0.0" });
const peers = new Map();

wss.on("connection", (ws) => {
  let myEmail = null;
  ws.on("message", (raw) => {
    const msg = JSON.parse(raw.toString());
    if (msg.type === "register") {
      myEmail = msg.email;
      peers.set(myEmail, ws);
      console.log(`Registered: ${myEmail}`);
      return;
    }
    const target = peers.get(msg.to);
    if (target && target.readyState === 1) target.send(JSON.stringify(msg));
  });
  ws.on("close", () => { if (myEmail) peers.delete(myEmail); });
});

console.log("Signaling server listening on ws://0.0.0.0:8080");
