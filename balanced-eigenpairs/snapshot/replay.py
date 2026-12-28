"""Verify local files and rerun the three finite checks with standard Python."""
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

base = Path(__file__).resolve().parent
if not __debug__:
    raise SystemExit("Run without optimization so assertions are enabled.")
rows = (base / "SHA256SUMS").read_text(encoding="utf-8").splitlines()
for row in rows:
    digest, path = row.split("  ", 1)
    if sha256((base / path).read_bytes()).hexdigest() != digest:
        raise SystemExit("File digest mismatch for " + path)
print("Verified", len(rows), "file digests", flush=True)
for name in ("balance", "pairing", "phase"):
    script = base / "checks" / (name + ".py")
    output = subprocess.check_output(
        [sys.executable, "-B", str(script)], text=True)
    if output != script.with_suffix(".txt").read_text(encoding="utf-8"):
        raise SystemExit("Output mismatch for " + name)
    print(output, end="", flush=True)
print("All three finite checks match the supplied outputs.")
