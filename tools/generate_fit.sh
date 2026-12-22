#!/bin/sh
# Reproduce all generated imports of Uniform2754ChainPhysicalInvoiceFit.
# Requires Python 3.10+, NumPy, C++17 and GMP. Set GMP_PREFIX if needed.
set -eu
if [ "$#" -ne 1 ] || [ -z "$1" ]; then
    echo "usage: $0 OUT" >&2
    exit 2
fi
root=$(CDPATH= cd "$(dirname "$0")/.." && pwd)
exec python3 -B - "$root" "$1" <<'PY'
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import shutil
import subprocess
import sys

root, dest = map(Path, sys.argv[1:])
if not __debug__:
    raise SystemExit("Run with Python assertions enabled")
gmp = os.environ.get("GMP_PREFIX")
if not gmp:
    gmp = next((p for p in ("/opt/homebrew/opt/gmp", "/usr/local/opt/gmp")
                if (Path(p) / "include/gmpxx.h").is_file()), None)

expected = {}
for family, count in (
    ("Uniform2754SmallPanel", 58), ("Uniform2754PairedLow", 210),
    ("Uniform2754PairedHigh", 49), ("Alias29", 45),
    ("Uniform2754OutsideTriple", 14), ("Uniform2754U", 3),
    ("Uniform2754FullPrice", 1), ("Uniform2754HighSourceOrbitPrices", 1),
):
    manifest = root / "data" / (family + ".sha256")
    rows = manifest.read_text().splitlines()
    if len(rows) != count:
        raise ValueError(f"Unexpected row count in {manifest}")
    for line in rows:
        digest, name = line.split()
        if name in expected or name != Path(name).name or not name.endswith(".lean"):
            raise ValueError(f"Duplicate or invalid output name {name}")
        expected[name] = digest

with TemporaryDirectory(prefix="fit-") as tmp:
    work = Path(tmp)
    for script, limit in (
        ("panel/generate.py", 2400), ("paired/low.py", 1200),
        ("paired/high.py", 1200), ("alias_tables/generate.py", 180),
        ("outside/generate.py", 180), ("invoice/generate.py", 180),
    ):
        print(f"Running {script}", flush=True)
        args = ["--gmp", gmp] if script == "panel/generate.py" and gmp else []
        subprocess.run([sys.executable, "-B", root / "generators" / script, work, *args],
                       check=True, timeout=limit)
    if {p.name for p in work.iterdir()} != set(expected):
        raise ValueError("Unexpected generated files")
    total = 0
    for name, digest in expected.items():
        data = (work / name).read_bytes()
        if sha256(data).hexdigest() != digest:
            raise ValueError(f"Digest mismatch for {name}")
        total += len(data)
    dest.mkdir(parents=True, exist_ok=True)
    for name in expected:
        shutil.copyfile(work / name, dest / name)
    print(f"Verified {len(expected)} Fit modules, {total} bytes")
PY
