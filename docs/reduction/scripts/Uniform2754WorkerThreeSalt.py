"""Exact checks for WorkerThreeSalt. Finite path examples use abstract labels only."""

from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so the checks are active")


def constants():
    f = F(1, 2**128)
    c = F(2**59 + 131, 131 * 2**179)
    assert c == F(2, 131 * 2**121) + F(1, 2**179)
    assert c / f == F(256, 131) + F(1, 2**51)
    assert f < c < 2 * f
    assert f + F(1, 135 * 2**121) + F(1, 2**184) <= c
    assert 2**127 * f == F(1, 2)
    assert F(1, 2**272) + 17 * f * f <= 17 * f * f + F(4, 2**272)
    print("floor", f, "c / floor", c / f, "cap * floor", 2**127 * f)
    return f, c


def reserve(n, seen, f, x):
    r = 1 - (x - f)
    return n * f + 1 - r**n * (1 - seen)


def accounts(f, c):
    checks = 0
    # Compare both branches with the one-step recursion, including endpoints.
    for n, seen, x in product(range(7), range(2), (f, c, F(1, 5), F(1))):
        r = 1 - (x - f)
        b = reserve(n, seen, f, x)
        ahead = reserve(n + 1, seen, f, x)
        assert ahead - b == f + (1 - seen) * r**n * (x - f)
        assert b + f <= ahead
        assert reserve(n, 1, f, x) - reserve(n, 0, f, x) == r**n
        # A disjoint ordinary fee and a mark can share the same reserve.
        for fee in (0, f / 2, f):
            prob = x - fee
            assert fee + (1 - prob) * b + prob * reserve(n, 1, f, x) <= ahead
        checks += 1
    print("reserve states", checks)


# A small cylinder with two messages. The index being compared is an
# arbitrary hidden label, not a key or a value from the real service.
P = 8


def path(code, answers, hidden):
    log = []
    verifier = False
    last = None
    state = 0
    for op in code:
        if op == "stop":
            break
        if op == "issue":
            if verifier:
                break
            # This private use never creates a public match.
            idx = None
            result = answers[state % 2]
            event = ("sign", state % 2)
        elif op == "other":
            idx = None
            result = (state + 1) % 2
            event = ("other", state)
        else:
            if op == "check":
                verifier = True
            if op == "again":
                if last is None:
                    break
                idx, message = last
            else:
                idx = (state + (op == "next")) % P
                message = state % 2
                last = idx, message
            event = ("check" if verifier else "read", idx, message)
            result = answers[message] if hidden == idx else (idx + message) % 2
        log.append((event, idx, result))
        state = (2 * state + result) % P
    return log


def cylinders():
    total = repeated = verify = unchanged = after = 0
    ops = ("here", "next", "again", "issue", "other", "check", "stop")
    for code, answers in product(product(ops, repeat=4), product(range(2), repeat=2)):
        base = path(code, answers, None)
        indices = [i for _, i, _ in base if i is not None]
        distinct = set(indices)
        hits = 0
        for p in range(P):
            true = path(code, answers, p)
            first = next((i for i, (_, a, _) in enumerate(true) if a == p), None)
            assert (first is not None) == (p in distinct)
            if first is None:
                assert true == base
                continue
            hits += 1
            assert true[:first] == base[:first] and true[first][:2] == base[first][:2]
            assert all(a != p for _, a, _ in base[:first])
            verify += int(base[first][0][0] == "check")
            unchanged += int(base[first][2] == true[first][2])
            after += int(base[first + 1 :] != true[first + 1 :])
        assert hits == len(distinct) <= len(indices) <= P // 2
        repeated += int(len(distinct) < len(indices))
        total += 1
    assert min(repeated, verify, unchanged, after) > 0
    print(
        "paths",
        total,
        "with repeats",
        repeated,
        "first verifier hits",
        verify,
        "equal replies",
        unchanged,
        "changed suffixes",
        after,
    )


def ledger():
    # A signed side charge is subtracted before cropping. Off rows are
    # identical in the two accounts and therefore need no inequality.
    ticks = range(5)
    rows = 0
    for audit, credit, side, retry, line in product(
        ticks, ticks, range(-4, 5), ticks, ticks
    ):
        if side > retry or audit + credit > line + side:
            continue
        net = max(0, audit + credit - side)
        assert audit + credit <= net + retry and net <= line
        rows += 1
    print("signed ledgers", rows)


def widened():
    # A branch with a violation shares all commands through the
    # disagreement. Its subsequent labels are unconstrained.
    logs = 0
    late = False
    for honest, label in product(product((None, 0, 1), repeat=4), range(2)):
        for end in range(1, len(honest) + 1):
            for tail in product((None, 0, 1), repeat=len(honest) - end):
                compared = honest[:end] + tail
                strike = int(label in compared)
                for debit in (F(0), F(1, 2), F(1)):
                    if debit + strike < 1:
                        assert label not in honest[:end]
                        late |= label in honest[end:]
                    logs += 1
    assert late

    rows = 0
    ticks = range(5)
    for audit, visits, distinct, side, retry, line in product(
        ticks, ticks, ticks, range(-4, 7), ticks, ticks
    ):
        if not (distinct <= visits and (distinct == 0) == (visits == 0)):
            continue
        if side > retry + distinct or audit + visits > line + side:
            continue
        net = max(0, audit + visits - side)
        assert audit + visits - distinct <= net + retry and net <= line
        rows += 1
    print("prefix comparisons", logs, "widened ledgers", rows)


if __name__ == "__main__":
    accounts(*constants())
    cylinders()
    ledger()
    widened()
