"""Check SignerLog's local refusal paths, honest retry bound and physical prices.

Run with Python 3.11 or later, -IB. The arithmetic uses exact fractions and
directed integer rounding. Local instruction tests supply the tree outcomes.
"""
import ast
from fractions import Fraction as Q
from hashlib import sha256
from math import comb
from pathlib import Path
import re
from struct import unpack
import sys

HERE = Path(__file__).resolve().parent
SRC = HERE.parents[2] / "src"
sys.path.insert(0, str(HERE))
import Uniform2754WorkerThreeSignerSlots as slots
import Uniform2754WorkerThreeSignerVisit as visit

N, K = 1 << 25, 26
O = (722181, 898520, 1090041, 1328199)
EXT = (1150000, 1100000, O[2], O[3])
PAD, PAID, LOG = slots.STATE + 40, slots.STATE + 8, 0x58200
# Launch, offer cap load, refusal increment, comparison, link, handler, length.
SITES = (
    (0x7164, 0x74CC, 0x262C, 0x7BC8, 0x7190, 0x8CE8, 12),
    (0x7164, 0x7C34, 0x262C, 0x83AC, 0x7248, 0x8CE8, 12),
    (0x7164, 0x8418, 0x262C, 0x8C10, 0x7300, 0x8CE8, 12),
    (0x1F64, 0x375C, 0x2BF4, 0x3DA8, 0x1F74, 0x8CD8, 13),
    (0x1E00, 0x4200, 0x3150, 0x48BC, 0x1E10, 0x143C, 5),
    (0x1C78, 0x4D2C, 0x372C, 0x53C0, 0x1C88, 0x142C, 4),
)
PLACES = (
    (1, 3, 8, 0), (2, 960, 7, 0), (511, 991, 511, 411),
    (0, 959, 255, 311), (3, 960, 511, 312), (511, 991, 0, 411),
)


def source(stem):
    return (SRC / (stem + ".lean")).read_text()


def machine():
    vm = slots.Image(source("SignImage2752"))
    name = "SignLogCode2752" if (SRC / "SignLogCode2752.lean").exists() else "SignLogImage2752"
    src = source(name)
    assert "⟨code, Signer.payload⟩" in src
    code = slots.literal(src, 32)
    digest = sha256(code).hexdigest()
    assert digest == "955d7e95a00bbb87c045ea7448fe2069c636a1e6f1a8fcae43256b5a23a025b5"
    words = unpack("<8006I", code)
    assert len(vm.ops) == 7964 and sum(x != y for x, y in zip(vm.ops, words)) == 54
    vm.ops = words
    print("SignerLog", len(words), digest)
    return vm


def put_digest(vm, p, start):
    counter = vm.x[25]
    answer = visit.digest(p, counter % 2)
    query = 3 + (((visit.START + counter) % visit.PERIOD) << 64) + (visit.MESSAGES[0] << 192)
    seen = []

    def reply(q):
        seen.append(q)
        return answer

    if start == visit.SCAN:
        vm.run(start, start + 4)
        start += 4
    end = vm.run(start, (visit.SCAN, visit.HALT, 0x1B48), reply=reply)
    assert seen == [query] and vm.x[25] == counter + 1
    return end


def refused(vm, site, p, paid, index, payments=K, stride=0):
    launch, cap, judge, sub, link, handler, length = SITES[site]
    row = max(0, site - 2)
    control = 0x100000 if row == 0 else 0xB2000
    a, b, c, d = p
    position = a + (b << 9) + (c << 19) + (d << 28)
    n = paid - 1
    vm.reset()
    vm.put(48, visit.MESSAGES[0], 32)
    for i, t in enumerate(visit.TOP):
        vm.put(4992 + 8 * i, slots.token(t))
    vm.put(slots.STATE, index)
    vm.put(slots.STATE + 16, visit.START, 16)
    vm.put(PAID, n)
    vm.put(PAD, 14)
    vm.put(LOG, n)
    vm.put(0x58000 + d, 0, 1)
    pair = 0x59000 + 64 * d + c // 8
    vm.put(pair, 0xFF ^ (1 << (c % 8)), 1)
    for j in range(n):
        vm.put(LOG + 8 * (j + 1), 2 * (position ^ ((j + 1) << 9)) + 1)
    vm.run(0x11CC, visit.SCAN)
    assert vm.x[26] == N - n * stride
    assert vm.x[25] == index and put_digest(vm, p, visit.SCAN) == 0x1B48
    assert vm.get(4320) == position and vm.get(PAID) == paid
    if row == 0:
        assert vm.get(4376) == 4 + site
    # The tree launch zeroes PAD. Its entry saves the real caller link in x3's frame.
    if row:
        # Supply the completed leaf builder at its own return address.
        vm.run(launch, (0x3E08, 0x491C, 0x5420)[row - 1])
        assert vm.x[1] == cap - 4
        vm.run(vm.x[1], cap)
    else:
        vm.run(launch, cap)
    assert vm.get(PAD) == 0 and vm.x[3] == control and vm.get(control) == link
    vm.run(cap, cap + 12)
    assert vm.get(control + 16, 4) == EXT[row]
    # Supply the result of the screen at the refusal increment. Resume after
    # each nonterminal refusal at the next such increment, with the callback link.
    for r in range(1, 15):
        vm.run(sub - 56, (0x20EC, 0x2648, 0x2C10, 0x316C)[row])
        assert vm.x[1] == sub - 48
        assert vm.run(judge, sub) == sub and vm.get(PAD) == r
        assert vm.x[3] == control and vm.x[10] == (4 if r == 14 else 0)
        if r < 14:
            # The saved phase here is zero, with credits still available.
            assert vm.run(sub, (sub + 48, link, 0x1450)) == sub + 48
    steps = []
    end = vm.run(sub, (0x1450, visit.HALT), trace=lambda pc, _: steps.append(pc))
    assert end == 0x1450 and steps[5] == link and steps[9] == handler
    assert len(steps) == 9 + length and vm.x[10] == 0
    assert vm.get(PAID) == paid and vm.get(4320) == position
    assert vm.get(LOG) == n + int(row <= 1)
    if row <= 1:
        key = (position >> 9) * 2 if row else position * 2 + 1
        assert vm.get(LOG + 8 * paid) == key
    elif row == 2:
        assert vm.get(pair, 1) == 255
    else:
        assert vm.get(0x58000 + d, 1) == 1
    end = vm.run(end, (visit.SCAN, visit.HALT))
    if paid == payments or index + 1 >= N - paid * stride:
        visit.check_exit(vm, end)
    else:
        assert end == visit.SCAN and vm.x[25] == index + 1
        again = p if not row else (a ^ 1, b, c, d)
        assert put_digest(vm, again, end) == visit.SCAN
        assert vm.get(PAID) == paid
        if not row and paid == 1:
            assert put_digest(vm, (a ^ 1, b, c, d), visit.SCAN) == 0x1B48
            assert vm.get(PAID) == 2


def paths(vm):
    for site, p in enumerate(PLACES):
        for paid in range(1, K + 1):
            refused(vm, site, p, paid, paid - 1)
        refused(vm, site, p, 1, N - 1)
    print("six sites,", len(SITES) * (K + 1), "refusal and retry cases")


ACC = Q(2**81 * 39 * 135 * 255**15 * 16773 * 5713, 2**256)
LAST = Q(512 * 512 * 813696 * 197 * 64 * 2**46 * 255**15 * 16773, 2**256)
ZR = 1 + Q(29613885, 10**13)
SCALE = 1 << 1024
B = tuple(Q(1, 1 << e) for e in (19, 23, 28, 34))
LOSS = (Q(39, 2**36) + Q(1, 2**79), Q(1, 2**33) + Q(1, 2**85),
        Q(1, 2**38) + Q(1, 2**86), Q(1, 2**44) + Q(1, 2**86))


def ceil(x):
    return -(-x.numerator // x.denominator)


def upper(x, n):
    """Fixed-point evaluation from the high bit, rounding up after every bit."""
    assert x >= 0 and n >= 0
    a, b = x.numerator, x.denominator
    y = SCALE
    for bit in bin(n)[2:]:
        p, q = (a, b) if bit == "1" else (1, 1)
        y = -(-(y * y * p) // (SCALE * q))
    return Q(y, SCALE)


def strict():
    census = source("Uniform2752ScreenCensus").split("def data :", 1)[1].split("def newV", 1)[0]
    rows = [tuple(map(int, row.split(","))) for row in re.findall(r"⟨([\d,\s]+)⟩", census)]
    assert len(rows) == 4 and all(len(row) == 8 for row in rows)
    bridge = source("Uniform2752BridgeStrict").split("def strict : Data where", 1)[1]

    def col(key):
        m = re.search(r"^  " + key + r" := fun(.*?)(?=^  [A-Z]+ :=|^\S|\Z)", bridge, re.M | re.S)
        ans = tuple(int(t) for t in re.findall(r"=> (\d+)", m[1]))
        assert len(ans) == 4
        return ans

    assert col("O") == O
    for i, j in (("O", 1), ("NX", 2), ("NS", 4), ("CT", 5), ("SR", 6)):
        assert col(i) == tuple(row[j] for row in rows)

    kh = (1 << 24) // 131
    q = col("Q")
    odds, price, old, new, share = [], [], [], [], []
    for i, (_, m, nx, ns, screened, ct, sr, h) in enumerate(rows):
        assert 0 < screened < ns < nx and kh * nx * ct <= 2**144
        x, rho = Q(kh * screened, 2**144), Q(nx - screened, nx)
        assert q[i] == ceil(rho * 10**7)
        assert 0 < 1 - ZR * (1 - x) and sr == ceil(10**10 * ZR * x / (1 - ZR * (1 - x)))
        veto = Q(q[i], 10**7)**14
        risk = LOSS[i] + upper(1 - x, m) + veto
        share.append(B[i] * Q(h, 10000))
        assert risk <= share[i] < B[i]
        old.append(risk)
        new.append(LOSS[i] + upper(1 - x, EXT[i]) + veto + B[i] / 8192 if i < 2 else risk)
        odds.append(B[i] + veto)
        price.append(Q(sr, 10**10))
        print("stage", i, "veto <= %d e-50, O <= %d e-18, N <= %d e-18" %
              (ceil(veto * 10**50), ceil(risk * 10**18), ceil(new[-1] * 10**18)))
    assert sum(share) == Q(313625551, 171798691840000)
    assert sum(new) < sum(old) < sum(share)
    return price, odds, new, sum(share)


def bits(x):
    j = x.denominator.bit_length() - x.numerator.bit_length()
    if x * (1 << j) > 1:
        j -= 1
    assert 1 < x * (1 << (j + 1)) <= 2
    return j


def tail(a, v):
    u = 1 - a
    assert 0 < v < a < 1
    scan = upper(u, N - K + 1) * sum(comb(N, j) * v**j * u**(K - 1 - j) for j in range(K))
    paid = (v / a)**K
    total = scan + paid
    assert total < Q(1, 2**395)
    print("scan, paid, sum (bits)", bits(scan), bits(paid), bits(total),
          "sum/target <= %d e-12" % ceil(total * 2**395 * 10**12))
    return total


def bounds(new, shares):
    assert ACC == Q(512 * 512 * 29 * 4992 * 2160 * 197 * 64 * 2**46 * 255**15 * 16773, 2**256)
    floor = ACC - (K - 1) * LAST
    assert floor >= Q(123456, 10**10) > Q(1, 120000)
    assert LAST <= ACC / 360 and ACC * shares < Q(1, 10**10)
    print("O, N retries per scan (upper, 1e-18)", ceil(ACC * shares * 10**18),
          ceil(ACC * sum(new) * 10**18))
    tail(Q(1, 120000), Q(1, 10**10))
    tail(floor, ACC * shares)
    tail(floor, ACC * sum(new))



# Exclusive tree endpoints, partner and twins cuts in the packed code.
TREES = (
    (0x3748, 0x39F0, 0x3B8C, 0x3E08),
    (0x41EC, 0x44C4, 0x46A0, 0x491C),
    (0x4D18, 0x4FC8, 0x51A4, 0x5420),
    (0x74C0, 0x7834, 0x79AC, 0x7C28),
    (0x7C28, 0x8018, 0x8190, 0x840C),
    (0x840C, 0x887C, 0x89F4, 0x8C70),
)
TOP = (0x5808, 0x5AD8, 0x5C74, 0x5E04)
LIMIT = 1 << 36


def words(vm, lo, hi):
    return vm.ops[(lo - 4096) // 4:(hi - 4096) // 4]


def plain(vm, lo, hi):
    ops = words(vm, lo, hi)
    return len(ops) + 3 * sum(w & 127 in (51, 59) and w >> 25 == 1 for w in ops)


def frames(vm):
    rows = []
    for i, (start, partner, twin, end) in enumerate((*TREES, TOP)):
        assert end - start <= 640 * 4
        if i < 6:
            assert words(vm, partner, partner + 16) == (
                0x03687863, 0x01886B83, 0x02080813, 0xFF7A9AE3)
            assert words(vm, twin, twin + 44) == (
                0x02880663, 0x00083983, 0x00D99E63, 0x00883983, 0x00F99A63,
                0x00100D13, 0x01A82E23, 0x01A42E23, 0x00C0006F, 0x02080813, 0xFD9FF06F)
        vm.reset()
        vm.x[3] = 0x100000 if 3 <= i < 6 else 0xB2000
        cap = SITES[(i + 3) % 6][1] if i < 6 else 0x581C
        vm.run(cap, partner - 0x9C, limit=300000)
        r = vm.x[6]
        caps = []
        for f in range(r + 64, vm.x[28] + 1, 64):
            base, limit = vm.get(f, 4), vm.get(f + 8, 4)
            assert 0 < base < limit < slots.ROM and (limit - base) % 32 == 0
            caps.append((limit - base) // 32)
        assert caps[::2] == caps[1::2]
        row = (vm.get(r + 12, 4), caps[0], sum(caps), sum(c*c for c in caps[::2]))
        rows.append(row)
    return rows


def segment_bounds(rows):
    assert [r[:2] for r in rows] == [(124, 11800), (78, 9270), (90, 10988),
                                      (128, 12250), (128, 12250), (128, 12250),
                                      (524288, 7183)]
    budgets = []
    for (_, _, c, p), m in zip(rows, (*EXT[1:], *([EXT[0]] * 3), 2), strict=True):
        linear = 640 * (24 * c + m + 4) + 256 * m + 14 * 65536 + 10**9
        bound = 90 * p + 16384 * c + 1024 * m + 1100000000
        assert 89 * p + linear < bound < LIMIT
        print("slots, pairs, steps", c, p, bound)
        budgets.append(bound)
    print("worst single segment, spare", max(budgets), LIMIT - max(budgets))


def obstruction(rows):
    side = (12126, 11673, 9216, 10927)
    for i, ((mod, cap, _, _), s) in enumerate(zip([rows[3], *rows[:3]], side, strict=True)):
        early = s**2 * (Q(1, mod) + Q(1, 2**120)) / EXT[i]
        assert s <= cap and early + LOSS[i] + (Q(1, 8192) if i < 2 else 0) < 1
    scans = sum(4 * s**2 + 5 * s * (s - 1) for s in side)
    steps = scans + 120 * (sum(EXT) - 4)
    cycles = steps + 129 * (sum(EXT) - 4) + 130 * (2 * 570411 + 917683)
    assert 14 * steps > LIMIT and 12 * cycles > LIMIT
    print("late first lists", scans, steps, cycles, "14 steps", 14 * steps, "12 cycles", 12 * cycles)



def sheet():
    data = source("Uniform2752StrictSheet")
    ws = ast.literal_eval(re.search(r"^  ws := (\[.*\])$", data, re.M)[1])

    def factor(a, b, c, d, e):
        assert d > 0 and 16 * a * d <= (d * b + c) * 3744996
        assert e**d >= 2**c * (10**12)**d
        return Q(e << b, 10**12)

    assert upper(1 / ZR, 3744996) < Q(1, 65536)
    z = [factor(*w) for w in ws]
    owner = factor(1250000, 5, 637, 1871, 1266159932313)
    ht0 = factor(1870411, 7, 6558, 6617, 1987677325728)
    weights = (Q(745, 1044), Q(943, 3393), Q(115, 13572))
    avg = sum(w * v for w, v in zip(weights, z[1:4]))
    assert sum(weights) == 1 and max(z[1:4]) <= Q(6, 5) * avg
    return z, avg, (avg * owner, ht0, z[10], z[11])


def prices(sr, odds, new):
    z, avg, hard = sheet()
    success = [x * y for x, y in zip(sr, [avg, *z[4:7]])]
    reuse = (Q(36, 2160 * 4992 * 512), Q(6, 2160 * 512), Q(6, 2160))

    def solve(paid):
        v = Q(1)
        for j in range(K - 1, -1, -1):
            gap = 1 - ZR * (1 - ACC + ACC * Q(j, 360))
            assert gap > 0
            v = Q(ceil(10**6 * ZR * ACC * paid(v, j) / gap), 10**6)
            assert v >= 1
        return z[0] * ZR * v

    # Reversed fresh coefficient, with the old repeat term held fixed.
    f = [z[i + 8] * odds[i] * (z[12 + i] if i < 3 else 1) for i in range(4)]

    def old(v, j):
        fresh = success[0] * z[7] + avg * f[0] * v
        for i in (1, 2, 3):
            fresh = success[i] * fresh + f[i] * v
        tail = success[2] * (success[3] * z[7] + f[3] * v) + f[2] * v
        repeat = z[15] * z[8] * (z[9] * (tail + z[13] * v) + z[12] * v)
        return fresh + j * reuse[0] * repeat

    reversed_price = solve(old)
    assert Q(101877082, 1000) < reversed_price < Q(101877084, 1000)
    print("old reversed (upper millionths)", ceil(reversed_price * 10**6))

    # Actual order. Only the two enlarged searches cost a success surcharge.
    success = [x + (B[i] * hard[i] if i < 2 else 0) for i, x in enumerate(success)]
    fail = [h * r for h, r in zip(hard, (*new[:2], *odds[2:]))]

    def log(v, j):
        fresh, extra = z[7], 0
        for i in range(4):
            fresh = success[i] * fresh + fail[i] * v
            if i < 3:
                term = reuse[i] * fresh
                for fixed in hard[i + 1:]:
                    term *= fixed
                extra += term
        return fresh + j * Q(6, 5) * extra

    moment = solve(log)
    assert Q(65505498628, 10**6) < moment < Q(65505498629, 10**6) < 65536
    print("logged (upper millionths)", ceil(moment * 10**6),
          "spare (lower millionths)", (65536 - moment) * 10**6 // 1)


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    vm = machine()
    paths(vm)
    sr, odds, new, shares = strict()
    bounds(new, shares)
    prices(sr, odds, new)
    rows = frames(vm)
    segment_bounds(rows)
    obstruction(rows)


if __name__ == "__main__":
    main()
