"""Encode the output literals of CompactJob, preserving each sixteen-bit cap."""
from __future__ import annotations

import argparse
import json
from itertools import accumulate
from pathlib import Path
import re

from Uniform2754ChainStorePackEmit import armor, bits, require

ROOT = Path(__file__).resolve().parent
HELPER = "Uniform2754ChainFootprintCaps"
PREFIX = "Uniform2754ChainRepairCompactJob"
BASE = re.compile(PREFIX + r"([0-9]+)K16")
FIELD = re.compile(r"(?m)^(def caps([01]) : Nat := )(0x[0-9a-f]+)$")
TERM = re.compile(r'\(s9_caps% "([^"]+)"\)')
HEADER = f"import {HELPER}\n"
SPANS = (4, 8, 12, 16, 24, 32, 64, 128)


def coordinate(value: int) -> int:
    m, e = divmod(value, 512)
    require(not e or m >= 64, "unnormalized cap")
    return 64*e + m


def prior(a: list[int], i: int) -> int:
    return a[i] if i >= 0 else 28288


def difference(a: list[int], i: int, p: int, q: int) -> int:
    x = a[i] - prior(a, i-p) - prior(a, i-q) + prior(a, i-p-q)
    d = (x + 32768) % 65536 - 32768
    return -2*d - 1 if d < 0 else 2*d


def code(z: int, w: int) -> tuple[int, int]:
    """Order-w Exp-Golomb code, with its unary length at the low end."""
    quotient, low = divmod(z, 1 << w)
    k = (quotient + 1).bit_length() - 1
    r = 1 << k
    body = (low << k) + quotient + 1 - r
    return r + (body << (k+1)), 2*k + w + 1


def path(a: list[int]) -> list[tuple[int, int]]:
    """Minimize actual bits over all available blocks, including every header."""
    n = len(a)
    tables = []
    for v in range(3, 11):
        for u in range(min(v, 8)):
            delta = [difference(a, i, 1 << u, 1 << v) for i in range(n)]
            for w in range(4):
                widths = (2*((z >> w) + 1).bit_length() + w - 1 for z in delta)
                tables.append((list(accumulate(widths, initial=0)), u, v, w))
    # Each nonfinal length is divisible by four.
    best = {n: 0}
    chosen = {}
    for i in reversed(range(0, n, 4)):
        candidates = []
        for h, length in enumerate(SPANS):
            j = min(i + length, n)
            c, u, v, w = min((t[j]-t[i], u, v, w) for t, u, v, w in tables)
            candidates.append((11 + c + best[j], j, h, u, v, w))
            if j == n:
                break
        size, *block = min(candidates)
        best[i], chosen[i] = size, block
    out = []
    i = 0
    while i < n:
        j, h, u, v, w = chosen[i]
        out.append((h + (u << 3) + ((v-3) << 6) + (w << 9), 11))
        for k in range(i, j):
            out.append(code(difference(a, k, 1 << u, 1 << v), w))
        i = j
    require(sum(length for _, length in out) == best[0], "inconsistent path")
    return out


def encode(value: int) -> str:
    require(0 <= value < 1 << 32768, "excessive cap table")
    n = max(1, (value.bit_length()+15) // 16)
    a = [coordinate((value >> (16*i)) & 65535) for i in reversed(range(n))]
    buf = 1
    for token, width in reversed(path(a)):
        buf = (buf << width) | token
    return armor((buf << 11) | (n-1))


def decode(s: str) -> int:
    buf = bits(s)
    buf, low = divmod(buf, 2048)
    count = low + 1
    a = []
    out = 0
    while len(a) < count:
        buf, h = divmod(buf, 2048)
        p, q, w = 1 << ((h >> 3) & 7), 8 << ((h >> 6) & 7), h >> 9
        require(p < q, "invalid lags")
        for _ in range(min(count-len(a), SPANS[h & 7])):
            require(buf > 1, "truncated code")
            k = (buf & -buf).bit_length() - 1
            require(k <= 16, "excessive unary length")
            buf >>= k+1
            hi = (1 << k) - 1 + (buf & ((1 << k) - 1))
            z = (hi << w) + ((buf >> k) & ((1 << w) - 1))
            buf >>= k+w
            require(z < 65536, "excessive residual")
            delta = -(z//2) - 1 if z & 1 else z//2
            i = len(a)
            base = prior(a, i-p) + prior(a, i-q) - prior(a, i-p-q)
            x = (base + delta) & 65535
            require(x < 32832, "invalid coordinate")
            a.append(x)
            e = max(0, (x >> 6) - 1)
            out = (out << 16) + ((x - 64*e) << 9) + e
    require(buf == 1, "invalid cap sentinel")
    return out


def reconstruct(text: str) -> str:
    require(text.startswith(HEADER), "wrong helper import")
    return TERM.sub(lambda m: hex(decode(m[1])), text[len(HEADER):])


def transform(name: str, source: str) -> str:
    require(BASE.fullmatch(name) and not TERM.search(source), "unexpected job source")
    sides = []

    def replace(m):
        require(int(m[2]) == len(sides), "duplicate or missing side")
        sides.append(m[2])
        return m[1] + f'(s9_caps% "{encode(int(m[3], 16))}")'

    text = HEADER + FIELD.sub(replace, source)
    require(len(sides) in (1, 2) and source.count("def caps") == len(sides), "unexpected cap fields")
    require(reconstruct(text) == source, f"source mismatch for {name}")
    return text


def overlay(inputs: dict[str, str]) -> dict[str, str]:
    require(inputs, "no sixteen-bit CompactJob inputs")
    out = {HELPER: (ROOT / (HELPER + ".lean")).read_text(encoding="utf8")}
    out.update((name, transform(name, inputs[name])) for name in sorted(inputs))
    return out


def comparisons(inputs: dict[str, str], output: dict[str, str]) -> dict[str, str]:
    lines = [HEADER]
    for name in sorted(inputs):
        job = BASE.fullmatch(name)[1]
        ns = "Uniform2754.ChainFootprint.Caps.Audit" + job
        lines.append(f"namespace {ns}")
        terms = TERM.finditer(output[name])
        for old, new in zip(FIELD.finditer(inputs[name]), terms, strict=True):
            lines.append(f"theorem side{old[2]} : {new[0]} = ({old[3]} : Nat) := rfl")
            lines.append(f"#print axioms side{old[2]}")
        lines.append(f"end {ns}\n")
    return {HELPER: output[HELPER], HELPER + "Audit": "\n".join(lines)}


def corpus(path: Path) -> dict[str, str]:
    """Read the staging data as text, separate from any completed job files."""
    result = {}
    for line in path.read_text(encoding="utf8").splitlines():
        record = json.loads(line)
        name = record["name"].removesuffix(".lean")
        text = record["source"]
        require(record["name"] == name + ".lean" and BASE.fullmatch(name), "invalid plan name")
        require(name not in result and isinstance(text, str), "invalid or duplicate plan")
        result[name] = text
    return result


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--jobs", type=Path, default=ROOT, help="CompactJob source directory")
    source.add_argument("--plans", type=Path, help="audit the staged plan data in JSONL format")
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--audit", action="store_true", help="compare to the original literals")
    parser.add_argument("--check", action="store_true", help="also run Lean in the project environment")
    args = parser.parse_args()
    dest = args.out.resolve()
    if dest.exists() and (not dest.is_dir() or any(dest.iterdir())):
        parser.error("expected a new or empty output directory")
    audit = args.audit or args.plans is not None
    if args.plans is not None:
        inputs = corpus(args.plans)
    else:
        inputs = {p.stem: p.read_text(encoding="utf8") for p in args.jobs.glob(PREFIX+"*K16.lean")
                  if BASE.fullmatch(p.stem)}
    packed = overlay(inputs)
    data = comparisons(inputs, packed) if audit else packed
    dest.mkdir(parents=True, exist_ok=True)
    for name, text in data.items():
        with (dest / (name + ".lean")).open("xb") as f:
            f.write(text.encode("utf8"))
    actual = {p.stem: p.read_bytes().decode("utf8") for p in dest.glob("*.lean")}
    require(actual == data, "emitted file mismatch")
    if not audit:
        require(all(reconstruct(actual[n]) == s for n, s in inputs.items()), "reconstruction mismatch")
    print("Jobs", len(inputs), "sides", sum(len(FIELD.findall(s)) for s in inputs.values()),
          "input bytes", sum(len(s.encode()) for s in inputs.values()),
          "packed bytes including decoder", sum(len(s.encode()) for s in packed.values()))
    if args.check:
        from Uniform2754ChainFootprintPanels import verify
        verify(dest, data)


if __name__ == "__main__":
    main()
