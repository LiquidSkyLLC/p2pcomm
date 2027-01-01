document.getElementById("grantBtn").addEventListener("click", async () => {
  try {
    const stream = await navigator.mediaDevices.getUserMedia({ audio: true, video: true });
    stream.getTracks().forEach(t => t.stop());
    document.getElementById("status").textContent = "Granted! You can close this tab.";
  } catch (err) {
    document.getElementById("status").textContent = "Error: " + err.message;
  }
});
