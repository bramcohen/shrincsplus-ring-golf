"""Compact proposed rows for the kernel-checked census. One input file per load."""
from argparse import ArgumentParser
from pathlib import Path
import lzma
import tarfile
import io


def write(directory, out, n):
    with tarfile.open(out/f"load{n}.tar.xz", "w:xz", preset=3) as tar:
        for u in (16, 32, 64):
            for b in range(11 if u == 16 else 5):
                for prefix in (("", "t") if 1 <= b <= 9 else ("",)):
                    key = f"{prefix}{n}_{u}_{b}"
                    content = (directory/key).read_bytes().splitlines()
                    data = b"\n".join(sorted(content)) + b"\n"
                    info = tarfile.TarInfo(key)
                    info.size = len(data)
                    tar.addfile(info, io.BytesIO(data))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    for n in range(7, 29):
        write(args.source / "pages", args.output, n)
    for m in range(6):
        with (args.source/f"rates28b{m}").open() as raw, lzma.open(
                args.output/f"bank{m}.xz", "wt", preset=3) as out:
            for line in raw:
                record = line.split()
                k, e, l, i = map(int, record[2:6])
                if (m == 0 and (i or e+l)) or (m and k+e+l > 10):
                    continue
                if any(int(x) for x in record[8:]):
                    out.write(" ".join(record[2:])+"\n")


if __name__ == "__main__":
    main()
