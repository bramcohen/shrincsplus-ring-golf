"""Rebuild the generated prerequisites of Uniform2754ChainLateProofDpDirectLow."""
import hashlib
import os
from pathlib import Path
import shutil
import sys
import tempfile
import time

BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[1]


def publish(directory, output, start):
    paths = []
    for line in (BASE / directory / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split()
        path = Path(name)
        if hashlib.sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"generated file differs from manifest: {name}")
        dest = output / name
        if dest.exists() and dest.read_bytes() != path.read_bytes():
            raise FileExistsError(dest)
        paths.append(path)
    for path in paths:
        if not (output / path).exists():
            shutil.copyfile(path, output / path)
    size = sum(path.stat().st_size for path in paths)
    print(f"{directory} {len(paths)} modules, {size} bytes, {time.process_time()-start:.2f} CPU seconds")


def main(output):
    output.mkdir(parents=True, exist_ok=True)
    sys.path.insert(0, str(BASE / "end"))
    with tempfile.TemporaryDirectory() as temp:
        previous = Path.cwd()
        try:
            os.chdir(temp)
            start = time.process_time()
            for path in [ROOT / "data/UniformSum.json", ROOT / "src/Alias29PinAllScalar.lean",
                         *sorted((BASE / "end").glob("*.lean"))]:
                shutil.copyfile(path, path.name)
            import end
            end.main()
            publish("end", output, start)
            start = time.process_time()
            sys.path.insert(0, str(BASE / "prefix"))
            for width in (16, 32, 64):
                file = ROOT / f"src/Uniform2754ChainPrefixProofTrace3U{width}Deck.lean"
                shutil.copyfile(file, file.name)
            import prefix
            prefix.main()
            publish("prefix", output, start)
        finally:
            os.chdir(previous)


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve())
