"""Exact margins and finite joint laws for JointLoss. Python 3.11+."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import subprocess

PIN = "c44b2cee020c808b955a0b6d4371afe43b3c990e"
HERE = Path(__file__).resolve().parent
FLOOR = F(1, 2**128)
P = FLOOR**2
BETA = 1 + F(1, 2**80)
PI = 17*P + F(4, 2**272)
EPS = F(1, 2**160)
C0 = 119808
B = 26*C0
MAX_T = 380721
MAX_Q = 2**127  # q = Q-2


def source(path):
    return subprocess.check_output(["git", "-C", HERE, "show", f"{PIN}:{path}"], text=True)


def inputs():
    assert "def perAction : ℚ := 17*(1/2^128)^2+4/2^272" in source("src/Uniform2754FinalOuter.lean")
    assert "def biasFactor : ℚ := 1+1/2^80" in source("src/Rates.lean")
    avg = source("src/Uniform2752FinalPTopsAvg.lean")
    assert avg.count("theorem witnessed_point2752_36c") == 6
    assert avg.count("(loss : expectedValue ") == avg.count("(top : actual ≤ ") == 6
    assert avg.count("actual ≤ ENNReal.ofReal ((1/2^132:ℚ):ℝ)") == 7
    assert "theorem law_rows " in source("src/Uniform2752MaskRows.lean")
    assert "| 6  => ⟨1, floorQ, 0⟩" in source("src/Uniform2752FinalPExtMeterRates.lean")
    assert "(frame q).isSome" in source("src/Uniform2752FinalPExtMeterBaseB.lean")
    assert "a.ori(6, 6, 4+(l<<8))" in source("generators/sign_image_2752.py")
    assert ".offer (layer % 4)" in source("src/Uniform2752PacketClassifier.lean")
    same = 0
    for layer, leaf in product(range(4), range(1024)):
        header = (leaf << 12) | 4 | (layer << 8)
        assert header % 256 == 4 and header >> 12 == leaf
        assert (header >> 8) % 16 == layer
        same += (header >> 12) % 4 == layer
    assert same == 1024
    print("header checks", 4096, "layer agrees with low leaf bits", same)


def delta(e):
    return F(1, 2**1500) + B * 2**40 * FLOOR * e


def budget(t, e):
    return t*FLOOR*(1-e) - 15*FLOOR/(16*BETA) - delta(e)


def limits():
    assert B == 3115008 and 3217187 - (B+1) == 102178
    assert 380724 - 2 > MAX_T
    assert C0*FLOOR <= F(1, 2**60)
    m = F(-(-2**64 // 131), 2**185)
    v = F(-(-2**64 // 135), 2**185)
    c = F(2**59+131, 131*2**179)
    g = m/(1-24*m)
    raised = (1+F(1, 2**60))*g
    assert m < g < raised <= FLOOR
    assert (1+C0*FLOOR)*g <= raised <= c-m
    assert 0 < v < m and v+FLOOR <= c
    assert delta(EPS) / FLOOR < F(1, 2**98)
    # The difference decreases in t and in the unusable mass.
    assert budget(MAX_T, EPS)/FLOOR > MAX_T - 1 + F(1, 16)
    assert MAX_Q*PI/FLOOR == F("8.500030517578125")
    assert budget(9, 0) < MAX_Q*PI < budget(10, EPS)
    assert 761440*MAX_Q*P < budget(MAX_T, EPS)
    print("minimum t to absorb q*pi at q=2^127", 10, "maximum reserved t", MAX_T)


def bridge():
    # Test the sharp boundary of (3) and its two sides, including the
    # positive part, with a credit concentrated on a different key.
    cases = 0
    for q, t, e in product((1, 9, 10, 380721, 380722, 2**40, MAX_Q),
                           (1, 9, 10, MAX_T), (F(0), EPS/3, EPS)):
        if t > q:
            continue
        u = 1-e
        b = budget(t, e)
        weights = (u/4, 3*u/4, e)
        bare = (F(0), q*FLOOR/4, F(1))
        pay = (bare[0] + t*FLOOR, bare[1] + t*FLOOR, F(1))

        def mean(z):
            return sum(w*x for w, x in zip(weights, z, strict=True))

        assert mean(pay) == mean(bare) + t*FLOOR*u
        for credit in (0, 3*q*P):
            for r in (-credit, 0, b, b+q*PI-P, b+q*PI, b+q*PI+P, 12*q*P):
                remaining = r + credit
                assert 0 <= remaining < weights[0] and 0 <= credit < weights[1]
                rest = (remaining/weights[0], 0, 0)
                offset = (0, credit/weights[1], 0)
                assert mean(rest) - mean(offset) == r
                total = max(F(0), r-b)
                gap = (total/u, total/u, 0)
                amount = tuple(x+y for x, y in zip(pay, gap))
                assert amount[-1] == 1 and mean(gap) == total
                assert tuple(max(x-y, 0) for x, y in zip(amount, gap)) == pay
                bound = FLOOR + BETA*(mean(bare) + delta(e) + r)
                assert bound == FLOOR/16 + BETA*(mean(pay) + r - b)
                assert bound <= FLOOR/16 + BETA*mean(amount)
                assert (mean(gap) <= q*PI) == (remaining <= credit+b+q*PI)
                if remaining <= credit + 6*(q-t)*P + q*(11*P + F(4, 2**272)):
                    assert mean(gap) <= q*PI and (t < 10 or total == 0)
                cases += 1
    print("joint debit cases", cases)


def signed():
    cases = 0
    for usable, win, inputs, middle, inactive, hit, signal, spare in product(
            range(2), range(2), range(3), range(3), range(2), range(2), range(2), range(2)):
        if not usable and (inputs or middle or inactive or hit or signal or spare):
            continue
        s = inputs + middle + inactive + int(hit or signal)
        rest = usable * win * (s == 0)
        unused = spare * FLOOR
        credit = s - win*(s > 0) + unused + (1-usable)*(1-win)
        assert credit >= 0
        assert win + credit == s + unused + rest + (1-usable)
        cases += 1
    print("pointwise balances", cases)


def product_key():
    # A two-element fibre and a singleton. The installed coefficient
    # overwrites a ghost. At the extra index the active word is at sk.
    # A change of base permutes the two normalized owner words.
    layouts = (0, 0, 1)
    nu = tuple(F(1, len(set(layouts))*layouts.count(u)) for u in layouts)
    bits = tuple(product(range(2), repeat=9))
    source_keys = Counter()
    dest_keys = Counter()
    fixed = Counter()
    for rho, weight in enumerate(nu):
        for sk in range(2):
            for ghost, extra, other, low, msg, deep, y0, y1, off_domain in bits:
                array = (extra, other) if sk == 0 else (other, extra)
                x = (ghost, *array, low, msg, deep, y0, y1)
                mask = (rho % 2, array[sk], y0)
                source_keys[rho, sk, x] += weight/(2*len(bits))
                fixed[mask, sk] += weight/(2*len(bits))
                # y0 is prescribed, y1 is free. Replace its word from
                # the service tape if the first response so directs.
                for start, reply, d0, d1 in product(range(2), repeat=4):
                    free = d1 if d0 == reply else y1
                    placed = (free, y0) if deep else (y0, free)
                    dest = (*array, start, reply, deep, *placed, off_domain)
                    dest_keys[rho, sk, dest] += weight/(2*len(bits)*16)
    for law in (source_keys, dest_keys):
        assert len(law) == len(nu)*2*256 and sum(law.values()) == 1
        assert all(w == nu[rho]/512 for (rho, _, _), w in law.items())
    assert all(fixed[m, 0] == fixed[m, 1] for m, _ in fixed)
    print("source and destination atoms", len(source_keys), len(dest_keys))


def replay(commands, tape, prefix):
    history, cache, memory = [], {}, []
    slots = fees = 0
    marked = signal = False
    for j, command in enumerate(("pad",)*prefix + commands):
        if command == "done":
            break
        # The suffix sees only the suffix history. The physical cache
        # here is shared, so the pad cache entry really is present.
        z = tape[j]
        seen = history[prefix:]
        if command == "pad":
            fees += 1
            reply = cache.setdefault(command, 0)
        elif command == "issue":
            reply = (len(seen) + sum(r for _, r in seen)) % 2
        elif command == "frame":
            reply = cache.setdefault(command, len(seen) % 2)
            signal |= reply == 1
        else:
            addr = (command, len(seen) % 2)
            fresh = addr not in cache
            reply = cache.setdefault(addr, z)
            if command == "save":
                slots += 1
                memory.append(z)
            elif fresh and slots:
                slots -= 1
                marked |= z == memory.pop()
            else:
                fees += 1
        history.append((command, reply))
    return history[prefix:], slots, memory, fees, marked, signal


def prefix():
    cases = 0
    for commands in product(("done", "issue", "frame", "save", "test"), repeat=4):
        for tape in product(range(2), repeat=4):
            suffix = replay(commands, tape, 0)
            for t in (1, 2):
                for ignored in product(range(2), repeat=t):
                    result = replay(commands, ignored+tape, t)
                    assert result[:3] == suffix[:3] and result[4:] == suffix[4:]
                    assert result[3] == suffix[3] + t
                    cases += 1
    print("padded histories", cases)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O so the checks are enabled")
    inputs()
    limits()
    bridge()
    signed()
    product_key()
    prefix()
