"""Generate the Alias29 tables needed for the physical invoice."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import argparse
import sys
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MANIFEST = ROOT / "data/Alias29.sha256"


def generate(dest):
    with TemporaryDirectory(prefix="alias-tables-") as tmp:
        work = Path(tmp)
        source = work / "inputs"
        shutil.copytree(ROOT / "data/alias_tables", source)
        for file in ("src/Alt131.lean", "data/paired/pairs.txt"):
            shutil.copyfile(ROOT / file, source / Path(file).name)
        for script in ("cost", "columns", "images", "gather"):
            subprocess.run([sys.executable, "-B", HERE / (script + ".py"),
                            source, MANIFEST], cwd=work, check=True, timeout=120)
        files = sorted(work.glob("*.lean"))
        expected = {name: digest for digest, name in
                    (line.split() for line in MANIFEST.read_text().splitlines())}
        if len(files) != 45 or set(expected) != {f.name for f in files}:
            raise ValueError("Unexpected Alias29 output set")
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
