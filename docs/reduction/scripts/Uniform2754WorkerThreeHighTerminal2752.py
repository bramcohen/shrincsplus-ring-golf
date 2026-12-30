"""Weighted terminal for the 408 high-load rows. See the same-stem note."""

import argparse
import os
import re
import shlex
import subprocess
import sys
import tempfile
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from hashlib import sha256
from math import ceil, comb, factorial
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeLarge as large

deep, fold, guard = large.deep, large.fold, large.guard
RATE = 2048
UNIT = 64
LIMIT = 46
EXACT = 6
CPP = "37b3f30ef687d09dbd6b502fc751a5c2ffbca915071570db4501268df0b12051"
KEYS = [(k, n, j) for n in range(29, 46) for k in range(3) for j in range(36, 44)]


def inputs():
    weights = large.early.weights()
    ws = {(True, k, n): weights[16 << k, n] for k, n, _ in KEYS}
    specs = [guard.spec_for(key, ws) for key in KEYS]
    assert len(set(specs)) == 408 and len(ws) == 51 and min(ws.values()) > 0
    return ws, specs


# Replace only the terminal and the output dimension. Keep every prefix
# update, including separate ceilings for pending modes at the last date.
FINISH = r"""
  int third(int a, int h, int z) const {
    int b = row.n-a, l = a-h-z;
    int p = b + 2*l + 4*z + 8*h;
    int q = b + 4*l + 16*z + 64*h;
    int r = b + 8*l + 64*z + 512*h;
    return p*p*p - 3*p*q + 2*r;
  }

  void finish(Profiles &out, int a, int c, int f, const Weight &v) const {
    require(0 <= c && c <= a && a <= row.n && row.n <= 45);
    int h = std::min(a, int(c || (f & 8)) + bool(f & 4) + bool(f & 2));
    int z = row.j % 4 == 0 && h < a;
    int top = third(a, std::min(a, 3), a > 3);
    int low = third(a, h, z);
    require(0 < low && low <= top);
    int mult = (64 * low + top - 1) / top;
    out[(row.n+1)*c+a] += mult * v;
  }

"""


def program_text():
    source = Path(fold.__file__).with_suffix(".cpp").read_bytes()
    assert sha256(source).hexdigest() == CPP
    code = source.decode()
    old = "8 * (n + 1) * (centers ? n + 1 : 1)"
    assert code.count(old) == 1
    code = code.replace(old, "(n + 1) * (n + 1)")
    return code[:code.index("  void finish(")] + FINISH + code[code.index("  void advance("):]


def compile_fold(path, alternate):
    code = program_text()
    if alternate:
        import deep_joint_census as joint
        code = code.split("int main() {")[0] + joint.CLOSE
    compiler = shlex.split(os.environ.get("CXX", "c++"))
    if Path("/opt/homebrew/include/boost").is_dir():
        compiler.extend(["-isystem", "/opt/homebrew/include"])
    subprocess.run([*compiler, "-std=c++17", "-O3", "-x", "c++", "-", "-o", str(path)],
                   input=code, text=True, check=True)


@cache
def rates(n, a, h, z):
    """Integer elementary symmetric coefficients before the Q divisions."""
    assert 0 <= h <= 3 and 0 <= z <= 1 and h+z <= a <= n
    p = [1]
    for v in [8]*h + [4]*z + [2]*(a-h-z) + [1]*(n-a):
        p = [x + v*y for x, y in zip([*p, 0], [0, *p], strict=True)]
    return tuple(p)


def upper(n, a):
    return rates(n, a, min(3, a), int(a > 3))


@cache
def multiplier(n, a, h, z):
    x, y = rates(n, a, h, z), upper(n, a)
    return fold.ceil_div(UNIT*x[3], y[3])


def check_rates():
    count = 0
    for n in range(29, 46):
        for a in range(n+1):
            y = upper(n, a)
            for h in range(min(3, a)+1):
                for z in range(min(1, a-h)+1):
                    x = rates(n, a, h, z)
                    code = multiplier(n, a, h, z)
                    assert 0 < code <= UNIT
                    # Exact cubic formula used by the C++ endpoint.
                    b, l = n-a, a-h-z
                    p, q, r = (b + 2**i*l + 4**i*z + 8**i*h for i in (1, 2, 3))
                    assert 6*x[3] == p**3 - 3*p*q + 2*r
                    for d in range(3, n+1):
                        assert x[d]*y[3] <= y[d]*x[3]
                        assert UNIT*x[d] <= code*y[d]
                        count += 1
    assert count == 174_624
    print("Degree comparisons", count)


def terminal(stop):
    """Integer V(k,b), denominator B. Only k+t <= 6 uses direct rows."""
    inv = guard.INVOICE_DEN
    if stop == 44:
        return inv, [[guard.invoices().get((k, b), 0) for b in range(LIMIT+1-k)]
                     for k in range(LIMIT+1)]
    assert stop == 40
    blocks = guard.bank()
    scale = guard.RADIX * guard.WORD_DEN**EXACT
    divisor = guard.WORD_DEN**(guard.EXACT-EXACT)
    assert guard.DIRECT_DEN == divisor*scale
    small = {}
    for k in range(EXACT+1):
        for t in range(EXACT+1-k):
            data = guard.direct(k, t, blocks)
            assert all(v % divisor == 0 for i, l, v in data)
            row = [(i, l, v//divisor) for i, l, v in data]
            assert sum(v for i, l, v in row) == scale*6**t
            small[k, t] = row

    @cache
    def worst(i, b):
        return max(guard.terminal(l, i, b) for l in range(5))

    def word(k, t, r):
        if k+t > EXACT:
            return scale*6**t * worst(k+t, r)
        return sum(w*guard.terminal(l, i, r) for i, l, w in small[k, t])

    def due(k, b):
        return sum(comb(b, t)*word(k, t, b-t) for t in range(b+1))

    values = [[due(k, b) for b in range(LIMIT+1-k)] for k in range(LIMIT+1)]
    assert len(small) == 28 and sum(map(len, values)) == 1128
    return inv*scale, values


def prices(stop):
    den, start = terminal(stop)
    table = {}
    extra = int(stop == 44)
    v = start
    for old in range(LIMIT):
        w = v
        for recent in range(LIMIT-old):
            table[old, recent] = tuple(row[0] for row in w)
            w = guard.shift(w, RATE+4*extra, 4, 16)
        v = guard.shift(v, RATE+extra, 1, 1)
    guard.check_prices(stop, start, table)
    return den, {j: guard.centered(table, stop, j) for j in range(stop-4, stop)}


def decode(spec, raw):
    u, n, j, cut = spec
    fold.validate_row(u, n, j, cut)
    values = list(map(int, raw.split()))
    assert len(values) == j+1+(n+1)**2 and min(values) >= 0
    assert raw == " ".join(map(str, values)) + " \n"
    drops, amounts = values[:j+1], values[j+1:]
    assert all(v < 1 << (257+t) for t, v in enumerate(drops))
    assert cut or not any(drops)
    states = []
    for i, y in enumerate(amounts):
        if y:
            c, a = divmod(i, n+1)
            assert c <= a and y < UNIT << (258+j)
            states.append((c, a, y))
    return states, fold.loss(u, n, drops)


def numerator(n, j, den, price, factors, states, loss):
    """One integer at scale 2^H B Q^(2n), plus the prefix and weight scales."""
    height = 45-j
    stop = 40 if j < 40 else 44
    factor = 1 << (height-(stop-1-j))
    counts = deep.counts(height) if j < 40 else {}
    tail = min(2*n, 1 << height)

    @cache
    def coefficients(a):
        e = upper(n, a)
        p = q = 0
        for d, (off, carried) in factors.items():
            t = factor*e[d]*RATE**(n-d)
            p += t*off
            q += t*carried
        rem = sum(2*e[d]*factorial(d)*b*RATE**(2*n-d)
                  for d, b in counts.items() if 11 <= d <= n)
        return p, q, rem*den*tail

    def cost(a, x, y):
        p, q, rem = coefficients(a)
        return p*x + q*y + rem

    top = cost(n, *map(max, zip(*(price(n, n, c) for c in range(n+1)), strict=True)))
    lost = UNIT*loss*top
    total = lost
    for c, a, y in states:
        v = cost(a, *price(n, a, c))
        assert 0 <= v <= top
        total += y*v
    return total, lost, (1 << (256+height))*UNIT*den*RATE**(2*n)


def collapse(n, j, raw):
    """Independent last update from deep_joint_census, before compatibility."""
    values = list(map(int, raw.split()))
    z = [0]*((n+1)**2)
    assert len(values) >= j+1 and min(values) >= 0
    seen = set()
    for key, w in zip(values[j+1::2], values[j+2::2], strict=True):
        pair, f = divmod(key, 16)
        a, c = divmod(pair, n+1)
        assert c <= a <= n and w > 0 and key not in seen
        seen.add(key)
        h = min(a, int(bool(c or f & 8)) + (f//4 % 2) + (f//2 % 2))
        m = int(j % 4 == 0 and h < a)
        z[(n+1)*c+a] += w * multiplier(n, a, h, m)
    return " ".join(map(str, values[:j+1]+z)) + " \n"


def second_pass(path, specs):
    import deep_joint_census as joint
    digest = sha256()
    with subprocess.Popen([path], stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          text=True) as proc:
        try:
            proc.stdin.write(fold.header())
            for spec in specs:
                proc.stdin.write(" ".join(map(str, spec)) + "\n")
                proc.stdin.flush()
                _, n, j, _ = spec
                raw = proc.stdout.readline()
                original = joint.close(n, j, raw)
                guard.decode(spec, original)
                digest.update(original.encode())
                yield collapse(n, j, raw)
        finally:
            proc.stdin.close()
            if proc.wait():
                raise RuntimeError("Independent last update failed")
    assert digest.hexdigest() == "99a8bed1ddc2cc5e4c68e8559d7111d612ff74d9fea196ad3d2b2a80fde23c4a"
    print("Joint transcript", digest.hexdigest())


def generate(specs, alternate):
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp)/"terminal"
        compile_fold(path, alternate)
        stream = second_pass(path, specs) if alternate else fold.generate(path, specs, centers=True)
        data = bytearray()
        for i, line in enumerate(stream, 1):
            data.extend(line.encode("ascii"))
            if i % 48 == 0:
                print("Rows", i, flush=True)
        assert i == len(specs)
        return bytes(data)


def ceilings():
    """Each printed ceiling belongs to one width, load and date."""
    note = HERE.parent / (Path(__file__).stem + ".md")
    front, section = note.read_text().split("## Row ceilings", 1)
    result = {}
    for line in section.splitlines():
        if not re.match(r"^\| (16|32|64) \|", line):
            continue
        u, n, *amounts = map(int, line.strip("|").split("|"))
        for j, t in zip(range(36, 44), amounts, strict=True):
            key = (16, 32, 64).index(u), n, j
            assert key not in result and t > 0
            result[key] = t
    assert result.keys() == set(KEYS)
    summary = front.split("## 5. Supply the two final fields", 1)[1].split("## 6.", 1)[0]
    totals = [0]*3
    for j in range(36, 44):
        by_width = [sum(result[k, n, j] for n in range(29, 46)) for k in range(3)]
        assert "| " + " | ".join(map(str, [j, *by_width, sum(by_width)])) + " |" in summary
        for k, v in enumerate(by_width):
            totals[k] += v
    assert "| Sum | " + " | ".join(map(str, [*totals, sum(totals)])) + " |" in summary
    digest = sha256()
    for j in range(36, 44):
        for k, n, date in KEYS:
            if date == j:
                digest.update(f"{16<<k} {n} {j} {result[k,n,j]}\n".encode("ascii"))
    assert digest.hexdigest() == "47374c335563ef4f90cb3b1883c6badae03b60eb55b7487b0e7007f299065e4d"
    return result


def read_rows(data, specs):
    digest = sha256(data).hexdigest()
    assert digest == "72dbee36a9e34470dd44c56255873e3b1fa7d3db06d164df55eb5a3901801967"
    lines = data.decode("ascii").splitlines(keepends=True)
    rows = {key: decode(spec, raw) for key, spec, raw in zip(KEYS, specs, lines, strict=True)}
    assert sum(len(states) for states, _ in rows.values()) == 40_030
    print("Pair transcript", digest)
    return rows


def calculate(ws, caps, rows):
    exact = lost = Q()
    for stop in (40, 44):
        den, price = prices(stop)
        for j in range(stop-4, stop):
            factors = guard.templates(j, stop)
            assert all(3 <= d <= (10 if stop == 40 else 17) for d in factors)
            if j < 40:
                deep.counts(45-j)
            ticks = Counter()
            for k, n, date in KEYS:
                if date != j:
                    continue
                key = k, n, j
                if rows is not None:
                    num, loss, scale = numerator(n, j, den, price[j], factors, *rows[key])
                    w = ws[True, k, n]
                    bill = w*num/scale
                    assert ceil(bill) == caps[key], key
                    exact += bill
                    lost += w*loss/scale
                ticks[16<<k] += caps[key]
            print("Date", j, ticks[16], ticks[32], ticks[64], sum(ticks.values()))
    if rows is not None:
        assert ceil(exact) == 108_970_544 and ceil(lost) == 728
        print("Recomputed", len(rows), "rows, single ceiling", ceil(exact),
              "including loss at most", ceil(lost))
    else:
        print("Read the printed ceilings. Recompute the prefixes with --full.")
    total = sum(caps.values())
    assert total == 108_970_753 < 114_961_936
    print("Final rows", len(caps), "ticks", total, "room", 114_961_936-total)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--full", action="store_true", help="run the weighted C++ fold")
    mode.add_argument("--via-last", action="store_true", help="use DeepJointCensus at the last date")
    mode.add_argument("--replay", type=Path, help="check a saved pair transcript")
    parser.add_argument("--save", type=Path, help="save a verified new transcript to a new file")
    args = parser.parse_args()
    if args.save and not (args.full or args.via_last):
        parser.error("--save needs --full or --via-last")
    if args.save and args.save.exists():
        parser.error("--save requires a new path")
    fold.validate_sources()
    fold.bounds(43)
    program_text()
    check_rates()
    ws, specs = inputs()
    caps = ceilings()
    data = None
    if args.full or args.via_last:
        data = generate(specs, args.via_last)
    elif args.replay:
        data = args.replay.read_bytes()
    rows = None if data is None else read_rows(data, specs)
    calculate(ws, caps, rows)
    if args.save:
        with args.save.open("xb") as f:
            f.write(data)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    main()
