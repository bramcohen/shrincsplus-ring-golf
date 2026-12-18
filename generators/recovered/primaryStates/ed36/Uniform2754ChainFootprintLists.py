"""Encode price lists in the rolling ledgers and the three owner searches."""
from __future__ import annotations

import argparse
from hashlib import sha256
from pathlib import Path
import re

from Uniform2754ChainStorePackEmit import ROOT as INPUT, armor, bits, require

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintLists"
HEADER = f"import {HELPER}\n"
PINS = {
    "HighSourceRollingBook": "3bfa28c6d6e0b8946dad62708ae4528dff3614d59e27315925918ee679ae04d1",
    "HighSourceRollingSparseBook": "0c9dee61e4f17287b102e352f9f515a81ba77674cab0d66c7d8cf4daca5b6178",
    "HighSourceRollingArchive": "074eead8309c96fa5ad85ed7efeeb8da5fea1c1e33a8da32654a7842026ddc5b",
    "U4": "2700ddeada9e0579b85d82256d66c81d14917711c88da48ac9ec174cacd94127",
    "U5": "21acf34930afe81471943069ba04a254031a639ebc80bc967edbe7295ed1c0e2",
    "U6": "55e5e1d4f968f789e866097f49dff8587c51fd22efda26c9628f10a011fa7033",
}
NAMES = tuple("Uniform2754" + key for key in PINS)
ROW = re.compile(r"\[[0-9, ]{52,}\]")
TERM = re.compile(r'\(s9_prices% "([^"]+)"\)')
SPANS = (1, 2, 4, 6, 8, 16, 32, 64)


def original(name: str) -> str:
    require(name in NAMES, "unknown list source")
    text = (INPUT / f"{name}.lean").read_text(encoding="utf8")
    require(sha256(text.encode()).hexdigest() == PINS[name[len("Uniform2754"):]], "list source changed")
    return text


def factor(x: int) -> int:
    if x == 0:
        return 0
    shift = (x & -x).bit_length()-1
    require(shift < 256, "excessive binary shift")
    return ((x >> shift) << 8) + shift


def variants(row: list[int]):
    if all(not x or x % (1 << 256) for x in row):
        yield 0, [factor(x) for x in row]
    diffs = [x-(1 << 64) for x in row]
    for order in range(1, 6):
        diffs = [x-prev for x, prev in zip(diffs, [0]+diffs)]
        yield order, [-2*v-1 if v < 0 else 2*v for v in diffs]


def partition(values: list[int]) -> tuple[int, int]:
    """Cheapest exact partition. Every block costs ten header bits and its fields."""
    n = len(values)
    best = [0]*(n+1)
    steps = {}
    for i in reversed(range(n)):
        choices = []
        for h, length in enumerate(SPANS):
            j = min(i+length, n)
            width = max(values[i:j]).bit_length()
            choices.append((10+(j-i)*width+best[j], j, h, width))
            if j == n:
                break
        cost, j, h, width = min(choices)
        best[i] = cost
        steps[i] = j, h, width
    buf = 1
    i = 0
    blocks = []
    while i < n:
        j, h, width = steps[i]
        blocks.append((i, j, h, width))
        i = j
    for i, j, h, width in reversed(blocks):
        for x in reversed(values[i:j]):
            buf = (buf << width) | x
        buf = (buf << 10) | (width << 3) | h
    require(buf.bit_length() == best[0]+1, "inconsistent block cost")
    return best[0], buf


def encode(row: list[int]) -> str:
    require(0 < len(row) <= 2048 and min(row) >= 0, "invalid row")
    options = []
    for mode, values in variants(row):
        if max(values).bit_length() <= 127:
            cost, buf = partition(values)
            options.append((cost, mode, buf))
    require(options, "unrepresentable row")
    _, mode, buf = min(options)
    return armor((buf << 14) | (mode << 11) | (len(row)-1))


def decode(s: str) -> list[int]:
    buf, header = divmod(bits(s), 1 << 14)
    mode, size = divmod(header, 2048)
    require(mode <= 5, "invalid difference order")
    values = []
    while len(values) <= size:
        buf, h = divmod(buf, 1024)
        width, span = divmod(h, 8)
        for _ in range(min(SPANS[span], size+1-len(values))):
            buf, v = divmod(buf, 1 << width)
            values.append(v)
    require(buf == 1, "invalid price sentinel")
    if not mode:
        require(all(x == 0 or (x >> 8) & 1 for x in values), "invalid odd part")
        return [(x >> 8) << (x & 255) for x in values]
    out = [-(v//2)-1 if v % 2 else v//2 for v in values]
    for _ in range(mode):
        for i in range(1, len(out)):
            out[i] += out[i-1]
    require(min(out) >= -(1 << 64), "negative price")
    return [x + (1 << 64) for x in out]


def reconstruct(text: str) -> str:
    require(text.startswith(HEADER), "wrong list decoder import")
    return TERM.sub(lambda m: str(decode(m[1])), text[len(HEADER):])


def generate(name: str, audit: bool = False) -> tuple[str, str]:
    source = original(name)
    checks = []

    def replace(m):
        row = [int(v) for v in m[0][1:-1].split(", ")]
        encoded = f'(s9_prices% "{encode(row)}")'
        j = len(checks)
        checks.append(f"theorem row{j} : {encoded} = ({m[0]} : List Nat) := rfl\n#print axioms row{j}")
        return encoded

    out = HEADER + ROW.sub(replace, source)
    index = NAMES.index(name)
    require(len(checks) == (156, 156, 78, 4, 5, 6)[index], "unexpected list count")
    require(reconstruct(out) == source, f"reconstruction mismatch for {name}")
    if not audit:
        return name, out
    namespace = f"Uniform2754.ChainFootprint.Lists.Audit{index}"
    lines = [HEADER, f"namespace {namespace}", "set_option maxRecDepth 64000",
             "set_option maxHeartbeats 13000000", *checks, f"end {namespace}", ""]
    return HELPER + "Audit" + str(index), "\n".join(lines)


def overlay(audit: bool = False) -> dict[str, str]:
    out = {HELPER: (ROOT / (HELPER + ".lean")).read_text(encoding="utf8")}
    out.update(generate(name, audit) for name in NAMES)
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--audit", action="store_true", help="compare each packed list with the original")
    parser.add_argument("--check", action="store_true", help="also run Lean in the project environment")
    args = parser.parse_args()
    data = overlay(args.audit)
    dest = args.out.resolve()
    if dest.exists() and (not dest.is_dir() or any(dest.iterdir())):
        parser.error("expected a new or empty directory")
    dest.mkdir(parents=True, exist_ok=True)
    for name, text in data.items():
        with (dest / (name + ".lean")).open("xb") as f:
            f.write(text.encode("utf8"))
    actual = {p.stem: p.read_bytes().decode("utf8") for p in dest.glob("*.lean")}
    require(actual == data, "emitted source mismatch")
    if not args.audit:
        require(all(reconstruct(actual[n]) == original(n) for n in NAMES), "list reconstruction failed")
    print("Emitted", len(data), "files,", sum(len(t.encode()) for t in data.values()), "bytes")
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        verify(dest, data)


if __name__ == "__main__":
    main()
