"""Build the generated modules between the Fit sources and PrefixProofAggregate."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse
import contextlib
import hashlib
import io
import os
import runpy
import shutil
import sys
import time

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[1]


def build(output, series):
    scripts = ["shapes", "ticks", "scalar", "orbit", "repair"]
    files = [BASE / "SHA256SUMS"]
    if series:
        for path in [*BASE.glob("*.csv"), ROOT / "src/Uniform2754ChainPrefixProofDetailedOffer.lean"]:
            shutil.copyfile(path, path.name)
        scripts.extend(["offer", "tail", "sides", "window"])
        files.append(BASE / "SERIES.sha256")
        files.append(BASE / "WINDOW.sha256")
        shutil.copyfile(ROOT / "src/Alias29ContactsRanks.lean", "Alias29ContactsRanks.lean")
    lines = [line for path in files for line in path.read_text().splitlines()]
    output.mkdir(parents=True, exist_ok=True)
    for path in (ROOT / "src/Alias29PinAllInvoice.lean", ROOT / "src/Alias29WaveNumbers.lean",
                 ROOT / "src/Uniform2754ChainLateProof.lean", ROOT / "data/UniformSum.json"):
        shutil.copyfile(path, path.name)
    manifest = {}
    for line in lines:
        digest, name = line.split()
        manifest[name] = digest
    for script in scripts:
        start = time.process_time()
        if script == "sides":
            previous_args = sys.argv
            try:
                sys.argv = ["Uniform2753SidesGen.py"]
                with contextlib.redirect_stdout(io.StringIO()):
                    runpy.run_path(str(BASE.parent / sys.argv[0]), run_name="__main__")
            finally:
                sys.argv = previous_args
        else:
            runpy.run_path(str(BASE / (script + ".py")))
        fresh = [Path(n) for n in manifest if Path(n).is_file()]
        for path in fresh:
            contents = path.read_bytes()
            if hashlib.sha256(contents).hexdigest() != manifest.pop(path.name):
                raise ValueError(f"unexpected digest for {path}")
        size = sum(p.stat().st_size for p in fresh)
        print(f"{script} {len(fresh)} modules, {size} bytes, {time.process_time()-start:.2f} CPU seconds")
    if manifest:
        raise ValueError(f"missing modules: {sorted(manifest)}")
    for line in lines:
        digest, name = line.split()
        target = output / name
        if target.exists():
            if hashlib.sha256(target.read_bytes()).hexdigest() != digest:
                raise FileExistsError(target)
        else:
            shutil.copyfile(name, target)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("--series", action="store_true", help="include the incomplete series tables")
    args = parser.parse_args()
    output = args.output.resolve()
    previous = Path.cwd()
    with TemporaryDirectory() as scratch:
        try:
            os.chdir(scratch)
            build(output, args.series)
        finally:
            os.chdir(previous)
