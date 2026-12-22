"""Reproduce the 58 SmallPanelComplete dependencies in an external directory."""
import argparse
import hashlib
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
MANIFEST = ROOT / "data/Uniform2754SmallPanel.sha256"


def prepare(work, gmp):
    for name in ("Alias29Alphabet.lean", "Alias29Pooled.lean"):
        shutil.copyfile(ROOT / "src" / name, work / name)
    for name in ("pack_join_moments.csv", "pack_rank_terminal.bin",
                 "Uniform2754HighSourceRollingBounds78_2_8.csv",
                 "Uniform2754HighSourceRollingBounds78_3_8.csv"):
        shutil.copyfile(ROOT / "data" / name, work / name)
    compiler = os.environ.get("CXX", "c++")
    flags = [compiler, "-std=c++17", "-O3"]
    paths = [] if gmp is None else ["-isystem", gmp / "include", "-L", gmp / "lib"]
    subprocess.run([*flags, *paths, HERE / "uniform2754_chain_rows.cpp",
                    "-lgmpxx", "-lgmp", "-o", work / "rows"], check=True, timeout=120)
    subprocess.run([*flags, "-march=native", HERE / "endpoints.cpp",
                    "-o", work / "endpoints"], check=True, timeout=120)


def generate(work):
    env = dict(os.environ, PYTHONPATH=os.pathsep.join(map(str, (HERE, HERE.parent))))

    def python(script, *args, stdout=None):
        subprocess.run([sys.executable, "-B", HERE / script, *args], cwd=work,
                       env=env, check=True, timeout=300, stdout=stdout)

    with (work / "profiles").open("wb") as profiles:
        python("uniform2754_chain_profiles.py", stdout=profiles)
    python("planes.py", "profiles")
    python("rolling.py")
    python("../Uniform2754ChainGuardGenerate.py")
    with (work / "profiles").open("rb") as profiles, (work / "raw").open("wb") as raw:
        subprocess.run([work / "rows"], cwd=work, stdin=profiles, stdout=raw,
                       check=True, timeout=900)
    python("rows.py", "raw")
    python("series.py", "raw")
    params = dict(env, LAM="1.2321", TOL="0.004", RATIO="2", PREC="12",
                  LANES="48", GUARDW="12", SHAPE="20")
    with (work / "raw").open("rb") as raw:
        subprocess.run([work / "endpoints", "28", "11", "1", "1", "48", "0",
                        "8", "9", "8", "4"], cwd=work, stdin=raw, env=params,
                       check=True, timeout=600, stdout=subprocess.DEVNULL)
    python("store.py", ".")
    for lane in ("0", "16"):
        python("detailed.py", lane)


def publish(work, dest):
    files = {}
    for line in MANIFEST.read_text().splitlines():
        digest, name = line.split()
        path = work / name
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Unexpected output for {name}")
        files[name] = path
    if len(files) != 58:
        raise ValueError("Incomplete panel manifest")
    dest.mkdir(parents=True, exist_ok=True)
    for name, path in files.items():
        shutil.copyfile(path, dest / name)
    print(f"Verified {len(files)} files, {sum(p.stat().st_size for p in files.values())} bytes")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--gmp", type=Path, help="GMP installation prefix")
    args = parser.parse_args()
    if not __debug__:
        parser.error("Run with assertions enabled")
    with tempfile.TemporaryDirectory(prefix="small-panel-") as scratch:
        work = Path(scratch)
        prepare(work, args.gmp)
        generate(work)
        publish(work, args.output)
