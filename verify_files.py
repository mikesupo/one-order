"""Verify the archive contents against SHA256SUMS, without external dependencies."""
from pathlib import Path
from hashlib import sha256

base = Path(__file__).resolve().parent
lines = (base / 'SHA256SUMS').read_text(encoding='utf-8').splitlines()
for line in lines:
    digest, name = line.split('  ', 1)
    path = (base / name).resolve()
    if not path.is_relative_to(base) or sha256(path.read_bytes()).hexdigest() != digest:
        raise SystemExit('Check failed for ' + name)
print(len(lines), 'file hashes matched.')
