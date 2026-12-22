"""Build the generated modules between the Fit sources and PrefixProofAggregate."""
from pathlib import Path
from tempfile import TemporaryDirectory
import hashlib
import os
import runpy
import shutil
import sys
import time

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[1]


def build(output):
    output.mkdir(parents=True, exist_ok=True)
    for path in (ROOT / "src/Alias29PinAllInvoice.lean", ROOT / "src/Alias29WaveNumbers.lean",
                 ROOT / "src/Uniform2754ChainLateProof.lean", ROOT / "data/UniformSum.json"):
        shutil.copyfile(path, path.name)
    manifest = {}
    for line in (BASE / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        manifest[name] = digest
    for script in ("shapes", "ticks", "scalar", "orbit", "repair"):
        start = time.process_time()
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
    for line in (BASE / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        target = output / name
        if target.exists():
            if hashlib.sha256(target.read_bytes()).hexdigest() != digest:
                raise FileExistsError(target)
        else:
            shutil.copyfile(name, target)


if __name__ == "__main__":
    output = Path(sys.argv[1]).resolve()
    previous = Path.cwd()
    with TemporaryDirectory() as scratch:
        try:
            os.chdir(scratch)
            build(output)
        finally:
            os.chdir(previous)
