"""Generate the q=7, width=16 two-transition kernel benchmark.

Run with generators/CounterFees.py (from bramcohen/w2-counter-fees)
on PYTHONPATH. See JoinedBench.md. Uses only the Python standard library.
"""

from contextlib import redirect_stdout
from pathlib import Path
import argparse
from collections import Counter
from itertools import product
from functools import cache
from math import perm
from CounterFees import catalogue, center, evaluate, broad


@cache
def tags(u, b, e, l, maxk, seen=True):
    """Refine signed mode totals into four tags. Compare sums to the independent untagged computation."""
    start = {16: 3, 32: 2, 64: 1}[u] if b == 1 else 4 if b == 0 else 0
    radix, rows = catalogue(b)
    out = Counter()
    for flags, mass, c, offers in rows:
        base = Counter()
        for mask in product(range(2), repeat=4):
            if any(mask[:start]) or any(a and r for a, r in zip(mask[1:], flags)):
                continue
            low = 2 * sum(mask[:2])
            high = 2 * sum(mask[2:])
            if low > e or high > l:
                continue
            s = perm(e, low) * perm(l, high) * mass
            if (3 - sum(mask[1:]) - sum(flags[:3])) % 2:
                s = -s

            def cost(values):
                z = sum(values[start:2]) ** (e - low) * sum(
                    values[max(start, 2) :]
                ) ** (l - high)
                for a, x in zip(mask, values):
                    z *= 128 * radix * (16 * radix + x) if a else 2
                return z

            a, b1 = map(cost, zip(*offers))
            parts = (
                [0, 0, a - b1, 2 * b1] if any(mask) else [8 * b1, 4 * (a - b1), 0, 0]
            )
            for h in range(2):
                if h and flags[3]:
                    continue
                if not (seen or h or any(mask[1:])):
                    continue
                for t, v in enumerate(parts):
                    if v:
                        base[mask[0], h, t] += v * s * (1 if h or flags[3] else -1)
        for (i, h, t), val in base.items():
            for k in range(maxk + 1):
                out[i, h, t, k] += val
                val *= c
    if seen:
        ref = evaluate(u, b, e, l, maxk)
        for i, h in product(range(2), repeat=2):
            for k in range(maxk + 1):
                assert sum(out[i, h, t, k] for t in range(4)) == ref[i][h][k]
    assert min(out.values(), default=0) >= 0
    return out


@cache
def tail(u, b, e, l, i, h, seen):
    start = {16: 3, 32: 2, 64: 1}[u] if b == 1 else 4 if b == 0 else 0
    r = 255 if b < 2 else 1445
    O = 1 << 768
    out = [0] * 4
    for rest in product(range(2), repeat=3):
        mask = (i, *rest)
        if any(mask[:start]) or not (seen or any(rest) or h):
            continue
        lo, hi = 2 * sum(mask[:2]), 2 * sum(mask[2:])
        if lo > e or hi > l:
            continue

        def g(v):
            p = [
                r * (32 * (not v) + c + d * O)
                for c, d in [(30, 2), (28, 4), (24, 8), (16, 16)]
            ]
            z = (
                r
                * perm(e, lo)
                * perm(l, hi)
                * sum(p[start:2]) ** (e - lo)
                * sum(p[max(start, 2) :]) ** (l - hi)
            )
            for a, x in zip(mask, p):
                z *= 128 * r * (16 * r + x) if a else 2
            return z

        x, y = g(0), g(1)
        if any(mask):
            out[2] += x - y
            out[3] += 2 * y
        else:
            out[0] += 8 * y
            out[1] += 4 * (x - y)
    if seen:
        assert sum(out) == broad(u, b, e, l, i)
    return out


@cache
def matrix(k, i, e, l):
    """Encode the 64 lanes in order (outgoing bit, tag, count)."""
    n = e + l
    v = 0
    for h, t in product(range(2), range(4)):
        if n <= 5:
            a = tags(16, 2, e, l, 7 - n)[i, h, t, k]
            w = 512
        else:
            a = tail(16, 2, e, l, i, h, True)[t] * center(2, k)
            w = 768
        for s in range(k + n + 1):
            y = (a >> (w * s)) % (1 << w)
            assert y.bit_length() <= 144
            v += y << (320 * (s + 8 * (t + 4 * h)))
    return v


def colors(n, t):
    return [4 if j == 0 and t >= 2 else 2 if j < t and t != 3 else 1 for j in range(n)]


def arrival(k, x, y, z, a, b):
    p = 1
    for c in colors(y, a):
        p *= 1 + ((8 if c == 4 else 0) << 35) + (2 * c << 280)
    for c in colors(z, b):
        p *= 1 + (2 * c << 35) + (2 << 280)
    return p * (1 + (1 << 35) + (1 << 280)) ** (7 - k - x - y - z)


@cache
def probe(k, i, x, y, z, a, b):
    p = arrival(k, x, y, z, a, b)
    v = 0
    for n in range(8 - k - x):
        r = sum(
            matrix(k, i, e, n - e) * ((p >> (35 * (e + 8 * (n - e)))) % (1 << 35))
            for e in range(n + 1)
        )
        v += 4096 ** (7 - n) * 23120 ** (7 - k - n) * (r % ((1 << 320) - 1))
    return v


def cases(k):
    for x in range(8 - k):
        for y in range(8 - k - x):
            for z in range(8 - k - x - y):
                for a in range(4 if y else 1):
                    for b in range(4 if z else 1):
                        yield x, y, z, a, b


@cache
def expand(k, i, e, l):
    v = matrix(k, i, e, l)
    return sum(((v >> (320 * j)) % (1 << 320)) << (384 * j) for j in range(64))


@cache
def packed(k, i, x, y, z, a, b, n):
    p = arrival(k, x, y, z, a, b)
    return sum(
        expand(k, i, e, n - e) * ((p >> (35 * (e + 8 * (n - e)))) % (1 << 35))
        for e in range(n + 1)
    )


def cost(k, i, x, y, z, t, a, b):
    """Reference dot product. Decode each count and tag separately."""
    value = 0
    for n in range(8 - k - x):
        c = k + n
        rem = min(y, 7 - x - c)
        v = packed(k, i, x, y, z, a, b, n)
        total = 0
        for h in range(2):
            for s in range(c + 1):
                w = sum(
                    (v >> (384 * (s + 8 * (tag + 4 * h)))) % (1 << 384)
                    for tag in range(4)
                )
                if w:
                    total += w * probe(s, h, c - s, x, rem, t, a if rem else 0)
        assert total < 2**384
        value += 4096 ** (7 - n) * 23120 ** (7 - k - n) * total
    return value


def emit_table(name, table):
    print(f"def {name} : Nat → Nat")
    for j, v in table.items():
        if v:
            print(f"  | {j} => {v:#x}")
    print("  | _ => 0")


def slice_check(k, i, second):
    name = ("Two" if second else "Slice") + f"{k}_{i}"
    print(f"namespace {name}")
    encode = expand if second else matrix
    emit_table(
        "matrix",
        {
            e + 8 * (n - e): encode(k, i, e, n - e)
            for n in range(8 - k)
            for e in range(n + 1)
        },
    )
    expected = Counter()
    bits = 448 if second else 320
    for x, y, z, a, b in cases(k):
        for t in range(4 if second and x else 1):
            v = cost(k, i, x, y, z, t, a, b) if second else probe(k, i, x, y, z, a, b)
            assert 0 <= v < 2 ** (448 if second else 203)
            block = (x * 8 + y) * 4 + t if second else x * 8 + y
            expected[block] |= v << (bits * (a + 4 * b + 16 * z))
    emit_table("expected", expected)
    test = "two" if second else "sweep"
    print(
        f"theorem ok : {test} matrix {k} expected = true := by decide +kernel\n#print axioms ok\nend {name}"
    )
    packed.cache_clear()


FIRST = """
def band (isY : Bool) (n t : Nat) :=
  let color := fun c : Nat => if isY then
    1 + ((if c == 4 then 8 else 0) <<< 35) + ((2*c) <<< 280)
    else 1 + ((2*c) <<< 35) + (2 <<< 280)
  let u := min n (min 2 t)
  let a := if t ≥ 2 then 1 else 0
  color 1 ^ (n-u) * color (if t == 3 then 1 else 2) ^ (u-a) * color 4 ^ a
def add (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => add f n + f n
def check (matrix : Nat → Nat) (k x y z a b expected : Nat) : Bool :=
  let p := band true y a * band false z b * (1+(1<<<35)+(1<<<280))^(7-k-x-y-z)
  let line := fun n => add (fun e =>
    let j := e+8*(n-e)
    matrix j * ((p >>> (35*j)) % (1<<<35))) (n+1)
  let v := add (fun n => 4096^(7-n)*23120^(7-k-n)*(line n % ((1<<<320)-1))) (8-k-x)
  v == expected

def every (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => every f n && f n
def sweep (m : Nat → Nat) (k : Nat) (word : Nat → Nat) :=
  every (fun x => every (fun y => every (fun z =>
    every (fun a => every (fun b =>
      let j := a+4*b+16*z
      check m k x y z a b ((word (x*8+y) >>> (320*j)) % (1<<<320)))
      (if z == 0 then 1 else 4)) (if y == 0 then 1 else 4))
      (8-k-x-y)) (8-k-x)) (8-k)
"""
SECOND = """
def prev (s h x y z a b : Nat) :=
  (fee (s*2+h) (8*x+y) >>> (320*(a+4*b+16*z))) % (1<<<320)
def reverseFee (c x y t a : Nat) :=
  let r := min y (7-x-c)
  let u := if r == 0 then 0 else a
  let part := fun h => add (fun s => prev s h (c-s) x r t u <<< (384*(7-s))) (c+1)
  let four := 1+(1<<<3072)+(1<<<6144)+(1<<<9216)
  ((part 0 <<< 12288)+part 1)*four
def compareRow (matrix : Nat → Nat) (k x y z t a b expected : Nat) : Bool :=
  let p := band true y a * band false z b * (1+(1<<<35)+(1<<<280))^(7-k-x-y-z)
  let line := fun n => add (fun e =>
    let j := e+8*(n-e)
    matrix j * ((p >>> (35*j)) % (1<<<35))) (n+1)
  let v := add (fun n =>
    let rev := reverseFee (k+n) x y t a
    4096^(7-n)*23120^(7-k-n)*(((line n * rev) >>> (384*63)) % (1<<<384))) (8-k-x)
  v == expected
def two (m : Nat → Nat) (k : Nat) (word : Nat → Nat) :=
  every (fun x => every (fun y => every (fun t => every (fun z =>
    every (fun a => every (fun b =>
      let j := a+4*b+16*z
      compareRow m k x y z t a b ((word (32*x+4*y+t) >>> (448*j)) % (1<<<448)))
      (if z == 0 then 1 else 4)) (if y == 0 then 1 else 4))
      (8-k-x-y)) (if x == 0 then 1 else 4)) (8-k-x)) (8-k)

"""


def generate(dest, second):
    base = "JoinedBenchSix" if not second else "JoinedBenchFive"
    dep = "JoinedBenchSix" if second else "Init"
    with (dest / (base + ".lean")).open("w") as f, redirect_stdout(f):
        print(
            "-- Generated by generators/JoinedBench.py from src/Alias29Alphabet.lean."
        )
        print(
            "-- Arithmetic benchmark only. Unit terminal and supplied coefficient tables."
        )
        print(
            f"import {dep}\nset_option maxRecDepth 32000\nset_option maxHeartbeats 3000000"
        )
        if second:
            print("def fee : Nat → Nat → Nat")
            for k, i in product(range(8), range(2)):
                print(f"  | {k*2+i} => Slice{k}_{i}.expected")
            print("  | _ => fun _ => 0")
        print(SECOND if second else FIRST)
        for k, i in product(range(8), range(2)):
            slice_check(k, i, second)


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("dest", type=Path)
    dest = p.parse_args().dest
    dest.mkdir(exist_ok=True, parents=True)
    generate(dest, False)
    generate(dest, True)
