"""Run standalone mathematical diagnostics with assertions enabled."""
import hashlib
from pathlib import Path
import subprocess
import sys

if sys.flags.optimize:
    raise SystemExit("Run without -O or PYTHONOPTIMIZE.")
base = Path(__file__).resolve().parent
for line in (base / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
    expected, name = line.split("  ", 1)
    if hashlib.sha256((base / name).read_bytes()).hexdigest() != expected:
        raise SystemExit("File hash mismatch for " + name)
print("SHA-256 manifest verified")
for name in ("blocks", "markers", "transfer"):
    program = base / "checks" / (name + ".py")
    result = subprocess.run([sys.executable, "-B", str(program)], cwd=base,
                            text=True, stdout=subprocess.PIPE, check=True)
    if result.stdout != program.with_suffix(".txt").read_text(encoding="utf-8"):
        raise SystemExit("Output mismatch for " + name)
    print(result.stdout, end="")
