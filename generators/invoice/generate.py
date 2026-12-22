"""Generate the five remaining physical invoice tables."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
from time import process_time

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / "data"
PRICES = ("FullPrice", "HighSourceOrbitPrices")


def prices(name, work):
    start = process_time()
    rows = []
    for line in (DATA / "invoice" / (name + ".txt")).read_text().splitlines():
        k, i, *fields = map(int, line.split())
        if name == "FullPrice":
            a, b = fields
            value = f"({a},{b})"
        else:
            value, = fields
        rows.append(f"  | {k},{i} => {value}")
    template = (HERE / (name + ".in")).read_text()
    path = work / f"Uniform2754{name}.lean"
    path.write_text(template.replace("@rows@", "\n".join(rows)))
    print(f"{name} {path.stat().st_size} bytes, {process_time()-start:.6f} CPU seconds")


def generate(dest):
    with TemporaryDirectory(prefix="invoice-") as tmp:
        work = Path(tmp)
        subprocess.run([sys.executable, "-B", HERE / "owners.py", DATA / "alias_tables"],
                       cwd=work, check=True, timeout=120)
        for name in PRICES:
            prices(name, work)
        expected = {}
        for family in ("U", *PRICES):
            manifest = DATA / f"Uniform2754{family}.sha256"
            for line in manifest.read_text().splitlines():
                digest, name = line.split()
                expected[name] = digest
        files = sorted(work.glob("*.lean"))
        if len(files) != 5 or set(expected) != {f.name for f in files}:
            raise ValueError("Unexpected invoice output set")
        for path in files:
            if hashlib.sha256(path.read_bytes()).hexdigest() != expected[path.name]:
                raise ValueError(f"Output mismatch in {path.name}")
        dest.mkdir(parents=True, exist_ok=True)
        for path in files:
            shutil.copyfile(path, dest / path.name)
        print(f"Verified {len(files)} modules, {sum(p.stat().st_size for p in files)} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    generate(parser.parse_args().output)
