"""Reconstruct the load-three counters from Lean gather packets."""
import argparse
from functools import cache
from hashlib import sha256
from itertools import product
from pathlib import Path
import re
import subprocess
import sys

WIDTHS = (16, 32, 64)
KINDS = ((16, 2), (16, 1), (32, 1), (64, 1))
PAIRS = [(e, l) for e in range(4) for l in range(4 - e)]
SOURCE = Path("src/Uniform2754ChainRadiusProofJointShiftLightQuote16S1.lean")


def from_alphabet():
    source = Path("src/Alias29Alphabet.lean").read_bytes()
    if sha256(source).hexdigest() != "f1a2b8ce9e867180e673a47bc49b8dc0ac0d4672a1a42916e69656b69da71210":
        raise ValueError("changed alphabet source")
    sys.path.insert(0, str(Path("generators/recovered/primaryStates/ed36").resolve()))
    try:
        from Uniform2754ChainFootprintPacketValues import evaluate, packets
    finally:
        sys.path.pop(0)
    result = {}
    for kind in KINDS:
        for (_, e, l, i, o), values in evaluate(packets.CASES.index(kind), source.decode()):
            if e+l <= 3:
                result[kind, e, l, i, o] = values
    return result


def extract():
    # One Lean process, sharing the packed tables across all reads.
    commands = ["import GatherCache2752", "open Alias29.PairLite"]
    for u, b in KINDS:
        for e, l in PAIRS:
            commands.append(f"#eval gatherCached {u} {b} {e} {l}")
    output = subprocess.run(["lean", "--stdin"], input="\n".join(commands) + "\n",
                            text=True, stdout=subprocess.PIPE, check=True).stdout
    return output


def read_packets(text):
    rows = {}
    if re.search(r"[^0-9(),\s]", text):
        raise ValueError("unexpected Lean output")
    values = [int(s) for s in re.findall(r"\d+", text)]
    if len(values) != len(KINDS) * len(PAIRS) * 12:
        raise ValueError("wrong packet count")
    it = iter(values)
    for kind, (e, l), i, o in product(KINDS, PAIRS, range(2), range(2)):
        rows[kind, e, l, i, o] = tuple(next(it) for _ in range(3))
    return rows


def windows(k):
    for x, y, z, ty, tz in product(range(4), repeat=5):
        if k+x+y+z <= 3 and (y or not ty) and (z or not tz):
            yield x, y, z, ty, tz


def incoming(u, b, den, k, window):
    x, y, z, ty, tz = window
    num = u if b <= 2 else 2*u-1 if b == 3 else 32*u-31 if b == 4 else 1

    def block(E, L):
        def palette(t, n, age):
            def entry(tag):
                a = 2*tag if age == 3 or tag == 4 else 0
                c = 2 if age == 3 else 2*tag
                return 1 + (a*E + c*L)*(den//4096)
            used, special = min(t, n), int(t == 2)
            return entry(1)**(n-used) * entry(2)**(used-special) * entry(4)**special

        return (palette(ty, y, 2) * palette(tz, z, 3)
                * (1 + num*(E+L))**(3-k-x-y-z))

    base = 1 + block(1, 1)
    code = block(base, base**4)
    return {(e, l): code // base**(e + 4*l) % base for e, l in PAIRS}


def step(packets, u, b, fees):
    kind = (u, 1) if b == 1 else (16, 2)
    den = 4096*(u-1) if b <= 2 else 8192*(u-1) if b == 3 else 131072*(u-1) if b == 4 else 4096
    radix = 255 if b < 2 else 1445

    @cache
    def cost(k, i, e, l):
        def field(o, s):
            return sum((v >> (1120*k + 160*s)) % (1 << 160)
                       for v in packets[kind, e, l, i, o])
        n = e + l
        return (den**(3-n) * (16*radix)**(3-k-n)
                * sum(field(o, s)*fees[o, s] for o in range(2) for s in range(k+n+1)))

    result = {}
    for k in range(4):
        result[0, k] = result[1, k] = 0
        for w in windows(k):
            digits = incoming(u, b, den, k, w)
            for i in range(2):
                total = sum(v*cost(k, i, e, l) for (e, l), v in digits.items()
                            if k+w[0]+e+l <= 3)
                result[i, k] = max(result[i, k], total)
    return result


def counters(packets):
    unit = 4096**3 * 8 * 23120**4 * 10**6 * 2**320
    seed = {(i, k): unit // 10**(15-k) if i == 0 and k < 2 else 0
            for i, k in product(range(2), range(4))}
    expected = {(int(h == "true"), int(k)): int(num, 16) for h, k, num in
                re.findall(r"\| (false|true), (\d+) => (0x[0-9a-fA-F]+)", SOURCE.read_text())}
    for u in WIDTHS:
        fees = seed
        for m in range(1, 7):
            fees = step(packets, u, 7-m, fees)
            if (u, m) == (16, 1) and fees != expected:
                raise ValueError(f"Quote16S1 mismatch: {fees}")
            for (i, k), value in sorted(fees.items()):
                yield f"{u} {m} {i} {k} {value:x}\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packets", type=Path, help="read a previous Lean export")
    parser.add_argument("--save-packets", type=Path, help="save the raw Lean export")
    parser.add_argument("--out", type=Path, help="write the counter rows")
    args = parser.parse_args()
    if args.packets or args.save_packets:
        text = args.packets.read_text() if args.packets else extract()
        if args.save_packets:
            args.save_packets.write_text(text)
        packets = read_packets(text)
    else:
        packets = from_alphabet()
    result = "".join(counters(packets))
    if args.out:
        args.out.write_text(result)
    print("Quote16S1 matched, rows", len(result.splitlines()), "sha256",
          sha256(result.encode()).hexdigest())


if __name__ == "__main__":
    main()
