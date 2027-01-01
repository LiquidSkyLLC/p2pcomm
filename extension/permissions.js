document.getElementById("grantBtn").addEventListener("click", async () => {
  const status = document.getElementById("status");
  try {
    const devices = await navigator.mediaDevices.enumerateDevices();
    const hasMic = devices.some(d => d.kind === "audioinput");
    const hasCam = devices.some(d => d.kind === "videoinput");
    if (!hasMic && !hasCam) {
      status.textContent = "No microphone or camera detected on this machine.";
      return;
    }
    const stream = await navigator.mediaDevices.getUserMedia({ audio: hasMic, video: hasCam });
    stream.getTracks().forEach(t => t.stop());
    const parts = [];
    if (hasMic) parts.push("Microphone");
    if (hasCam) parts.push("Camera");
    status.textContent = `${parts.join(" & ")} granted! You can close this tab.`;
  } catch (err) {
    status.textContent = "Permission denied: " + err.message;
  }
});
