"""Generate the 49 paired high modules and compare each with its reference hash."""
import argparse
import hashlib
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
DATA = HERE.parents[1] / "data"


def generate(dest):
    with tempfile.TemporaryDirectory(prefix="paired-high-") as folder:
        work = Path(folder)
        for name in ("menus", "tiles", "broad"):
            subprocess.run([sys.executable, "-B", HERE / (name + ".py"),
                            DATA / "paired"], cwd=work, timeout=900, check=True)
        manifest = DATA / "Uniform2754PairedHigh.sha256"
        expected = {name: digest for digest, name in
                    (line.split() for line in manifest.read_text().splitlines())}
        files = sorted(work.glob("*.lean"))
        if len(files) != 49 or set(expected) != {f.name for f in files}:
            raise ValueError("Unexpected paired high module set")
        for path in files:
            if hashlib.sha256(path.read_bytes()).hexdigest() != expected[path.name]:
                raise ValueError(f"Mismatch in {path.name}")
        dest.mkdir(parents=True, exist_ok=True)
        for path in files:
            shutil.copyfile(path, dest / path.name)
        print(f"Verified {len(files)} modules, {sum(p.stat().st_size for p in files)} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    generate(parser.parse_args().output)
