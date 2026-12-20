"""Generate integer factor tables for the early shared-pin window."""

import math
from collections import defaultdict
from itertools import product
from types import SimpleNamespace

from forest_envelope import D, N, ceil


def rates(u, q):
    # Above t=6 the zero flags agree. Below t=7 we only use pp <= 1.
    w = [q * ((u * 2**t + 2048) // N) * D for t in range(47)]
    lo = [v // (u * 2**t) if t >= 7 else 0 for t, v in enumerate(w)]
    hi = [ceil(v, u * 2**t) if t >= 7 else 0 for t, v in enumerate(w)]
    L, U = lo[:], hi[:]
    for t in range(45, 6, -1):
        L[t] = (lo[t] + L[t + 1]) ** 2 // D
        U[t] = ceil((hi[t] + U[t + 1]) ** 2, D)
    p = [ceil(D * U[t + 1], lo[t] + U[t + 1]) if t >= 7 else D for t in range(46)]
    A = [ceil(D**2, x) if x else 0 for x in L]
    B = [ceil(D**2, lo[t] + L[t + 1]) if t >= 7 else 0 for t in range(46)]
    return p, A, B


def rate_caps(u, q):
    if u:
        return rates(u, q)
    return [list(map(max, zip(a, b))) for a, b in zip(rates(16, q), rates(64, q))]


U = 1 << 112
ROOT = (1, N - 1)


def backwards(q):
    p, A, B = rate_caps(0, q)
    edge = [[[0] * N for _ in ROOT] for t in range(46)]
    K = [[0, 0] for t in range(46)]
    s = [[0] * N for _ in ROOT]
    for t in range(45, 0, -1):
        k = [
            max(
                (D * D + p[t] * s[b][(2 * i - b) % N])
                * (D * D + p[t] * s[b][(2 * i + 1 - b) % N])
                for b in range(2)
            )
            for i in range(N)
        ]
        s = [[0] * N for _ in ROOT]
        for b, root in enumerate(ROOT):
            K[t][b] = k[root]
            for i in range(N):
                gap = (i - root) % N
                side = gap in (1024, 1025)
                if t < 8:
                    # Only ordinary descendants queried before date 8.
                    if gap and not side:
                        s[b][i] = ceil(k[i], D**3) - D
                    edge[t][b][i] = U if gap else 0
                    continue
                if gap == 0:
                    s[b][i] = ceil(k[i] * A[t], D**4)
                elif side:
                    s[b][i] = ceil(k[i] * B[t], D**4)
                else:
                    s[b][i] = ceil(k[i], D**3) - D
                v = s[b][i]
                if gap:
                    edge[t][b][i] = ceil(
                        U * p[t - 1] * (v + (0 if side else D)), D**2 + p[t - 1] * v
                    )
    return K, edge, B


def early_safe():
    # Endpoints for all possible descendant subtrees of early roots.
    live = set()
    for t in range(1, 8):
        for b in range(2):
            assert all(
                (i - ROOT[b]) % N not in (0, 1024, 1025) for j, i in live if j == b
            )
        live.update(enumerate(ROOT))
        live = {
            (bit, (2 * i + c - bit) % N)
            for _, i in live
            for bit in range(2)
            for c in range(2)
        }


def step(e, bit, parent, hi, lo):
    m, raw = [], []
    for i in range(N):
        a = (i + bit) * 1025 % N
        j = (a - 1025) % N
        inc = max(hi[a] + hi[j], lo[a] + lo[j])
        direct = parent in (a, j)
        v = ceil(e[i] * (inc + U * direct), U)
        m.append(v)
        raw.append(e[i] if direct else v)
    return m, raw


def runs(raw, bond, root):
    # Reverse order along sh, cut at forbidden root.
    a, z = 0, U
    for j in range(1, N):
        v = raw[(root - 1024 * j) % N]
        z = ceil(z * (U**2 + v * a), U**2)
        a = ceil((U + a) * bond * v, U * D)
    return z


def envelope(q):
    early_safe()
    _, edge, beta = backwards(q)
    prev = [[0] * N for _ in range(4)]
    raw = {}
    z = U
    for t in range(2, 46):
        cur = []
        worst = U
        for w in range(4):
            b = w % 2
            mass, r = step(edge[t][b], b, ROOT[w // 2], prev[w // 2 + 2], prev[w // 2])
            cur.append(mass)
            if t >= 10:
                worst = max(worst, runs(r, beta[t], ROOT[b]))
            if t in (11, 12, 13):
                raw[t, w] = r
        z = ceil(z * worst, U)
        prev = cur
    assert z * 1000 < 1001 * U
    return edge, beta, raw


class Net:
    def __init__(self):
        self.dom = []
        self.f = []

    def var(self, k):
        self.dom.append(k)
        return len(self.dom) - 1

    def put(self, ids, fn):
        table = {}
        for row in product(*(range(self.dom[i]) for i in ids)):
            v = fn(*row)
            if v:
                table[row] = v
        self.f.append((tuple(ids), table))

    def plan(self, tie):
        """Eliminate the smallest joint scope, varying only the tie order."""
        graph = [set() for _ in self.dom]
        for scope, _ in self.f:
            for i in scope:
                graph[i].update(scope)

        def size(s):
            return math.prod(self.dom[i] for i in s)

        costs = list(map(size, graph))
        pool = set(range(len(self.dom)))
        order, sizes = [], []
        while pool:
            v = min(pool, key=lambda i: (costs[i], i * tie % 257, i))
            sizes.append(costs[v])
            pool.remove(v)
            live = graph[v] - {v}
            for j in live:
                graph[j].remove(v)
                graph[j].update(live)
                costs[j] = size(graph[j])
            order.append(v)
        return max(sizes), sum(sizes), order

    def order(self):
        best = self.plan(1)
        for tie in (
            256,
            31,
            175,
            47,
            251,
            53,
            11,
            159,
            197,
            73,
            137,
            37,
            103,
            223,
            13,
            17,
            3,
        ):
            if best[0] <= 2048:
                break
            best = min(best, self.plan(tie))
        return best[-1]

    def contract(self, order, emit=None):
        fs = [(s, a, j) for j, (s, a) in enumerate(self.f)]
        count = len(fs)
        for i in order:
            sub = [(s, a, j) for s, a, j in fs if i in s]
            fs = [(s, a, j) for s, a, j in fs if i not in s]
            ids, table, prev = sub[0]
            for s, a, other in sub[1:]:
                common = [k for k in s if k in ids]
                left = tuple(ids.index(k) for k in common)
                right = tuple(s.index(k) for k in common)
                tail = tuple(j for j, k in enumerate(s) if k not in ids)
                match = defaultdict(list)
                for row, v in a.items():
                    match[tuple(row[j] for j in right)].append(
                        (tuple(row[j] for j in tail), v)
                    )
                new = {}
                for row, v in table.items():
                    for suffix, w in match.get(tuple(row[j] for j in left), ()):
                        new[row + suffix] = ceil(v * w, U)
                ids += tuple(s[j] for j in tail)
                table = new
                if emit:
                    emit(count, ids, table, "join", prev, other)
                prev = count
                count += 1
            k = ids.index(i)
            reduced = defaultdict(int)
            for row, v in table.items():
                reduced[row[:k] + row[k + 1 :]] += v
            ids = ids[:k] + ids[k + 1 :]
            if emit:
                emit(count, ids, reduced, "total", prev, i)
            fs.append((ids, reduced, count))
            count += 1
        value = U
        prev = None
        for ids, table, j in fs:
            if ids:
                raise ValueError("incomplete schedule")
            value = ceil(value * table.get((), 0), U)
            if prev is None:
                prev = j
            else:
                if emit:
                    emit(count, (), {(): value}, "join", prev, j)
                prev = count
                count += 1
        if emit:
            emit(prev, (), {(): value}, "end", None, None)
        return value


def mm(a, b):
    return [
        [sum(ceil(x * y, U) for x, y in zip(row, col)) for col in zip(*b)] for row in a
    ]


def direct(m, net, flag):
    for t in range(11, 14):
        beta = ceil(m.B[t] * U, D)
        last = None
        eye = [[U, 0, 0], [0, U, 0], [0, 0, U]]
        mat = eye
        for j in range(1, N):
            x = (m.R[t] + j) % N
            w = m.raw[t, x]
            v = ceil(beta * w, U)
            skip = [[U, w, 0], [0, 0, v], [U, 0, v]]
            if (t, x) not in flag:
                mat = mm(mat, skip)
                continue
            hit = [[0, U, 0], [0, 0, beta], [0, 0, beta]]
            pair = [mm(mat, skip), mm(mat, hit)]
            now = net.var(3)
            if last is None:
                net.put([flag[t, x], now], lambda h, y, p=pair: p[h][0][y])
            else:
                net.put([last, flag[t, x], now], lambda u, h, y, p=pair: p[h][u][y])
            last = now
            mat = eye
        net.put([last], lambda u, p=mat: p[u][0] + p[u][2])


def load(w, env):
    edge, beta, raw = env
    m = SimpleNamespace(E={}, raw={}, R={}, B=beta)
    for t in range(8, 14):
        b = int(w[t - 1])
        m.R[t] = (4 * b - 2) % N
        for i in range(N):
            j = 1024 * i % N
            m.E[t, i] = edge[t][b][j]
            if t >= 11:
                m.raw[t, i] = raw[t, 2 * int(w[t - 2]) + b][j]
    return m


def forest(m, w, net, flag):
    occ = defaultdict(list)

    def node(t, x, parent):
        if x == m.R[t]:
            return None
        kids = []
        if t < 13:
            for k in (0, 1):
                v = node(t + 1, 2 * (x + int(w[t]) - k) % N, x)
                if v is not None:
                    kids.append(v)
        b = flag.get((t, x))
        if not kids and b is None:
            return None
        a = net.var(2)
        if b is not None:
            occ[t, x].append((parent, a))

        def check(y, *args):
            use = any(args[: len(kids)]) or (b is not None and args[-1] and y)
            return (m.E[t, x] if y else U) if use == y else 0

        if t == 13:
            # The final-site count below already forces every occurrence
            # off at an unflagged site. There are no children to check.
            net.put([a], lambda y: m.E[t, x] if y else U)
        else:
            net.put([a] + kids + ([] if b is None else [b]), check)
        return a

    for i in range(-int(w[:2], 2) * 64 - 63, 256 - int(w[:2], 2) * 64):
        if i:
            node(8, (-2 * i) % N, None)
    for t in range(8, 13):
        for k in (0, 1):
            node(t + 1, 2 * (m.R[t] + int(w[t]) - k) % N, m.R[t])
    for (t, x), b in flag.items():
        inds = occ[t, x]
        y = (1025 * x - int(w[t - 1])) % N
        pa = [y, (y + 1) % N]

        def legal(hit, *args, inds=inds, t=t, pa=pa):
            if not hit:
                return U
            chosen = [p for (p, a), s in zip(inds, args) if s]
            return U * (
                len(chosen) == 1 and (m.R[t - 1] not in pa or chosen[0] == m.R[t - 1])
            )

        if t != 13:
            net.put([b] + [a for p, a in inds], legal)
            continue
        # Sum the eligible terminal occurrences using binary prefix
        # counts. A valid assignment has a unique sequence of counts.
        allowed = []
        for p, a in inds:
            if m.R[t - 1] in pa and p != m.R[t - 1]:
                net.put([a], lambda y: U * (y == 0))
            else:
                allowed.append(a)
        if len(allowed) < 3:
            net.put([b] + allowed, lambda hit, *ys: U * (hit == sum(ys)))
            continue
        acc = allowed[0]
        for j, a in enumerate(allowed[1:]):
            nxt = b if j == len(allowed) - 2 else net.var(2)
            net.put([nxt, acc, a], lambda z, x, y: U * (z == x + y))
            acc = nxt


def run(w, env, r=2):
    m = load(w, env)
    net = Net()
    flag = {
        (t, i % N): net.var(2)
        for t in (11, 12, 13)
        for i in range(-2 * r, 2 * r + 2)
        if i % N != m.R[t] and (t != 11 or i != 0)
    }
    forest(m, w, net, flag)
    direct(m, net, flag)
    return net


def pack(values, bits):
    n = 0
    for v in reversed(values):
        if not 0 <= v < 1 << bits:
            raise ValueError((v, bits))
        n = (n << bits) + v
    return hex(n)


def encode(net, order, value, name):
    # Little-endian, with index zero at the low end of each Nat.
    lines = [
        "-- Generated by generators/early_contraction.py from the case in the module name.",
        f"namespace {name}",
        f"def scale : Nat := {U}",
        f"def domains : Nat := {pack(net.dom, 2)}",
        f"def schedule : Nat := {pack([i + 1 for i in order], 8)}",
        "def factors : List (Nat × Nat) := [",
    ]
    entries = []
    for ids, table in net.f:
        scope = pack([i + 1 for i in ids], 8)
        rows = []
        for row, v in sorted(table.items()):
            index = 0
            for i, x in zip(ids, row):
                index = index * net.dom[i] + x
            if index >= 1 << 32:
                raise ValueError(index)
            rows.append((v << 32) + index)
        entries.append(f"  ({scope}, {pack(rows, 224)})")
    lines.append(",\n".join(entries) + "]")
    lines.extend(
        [
            f"def upper : Nat := {value}",
            "theorem budget : scale ≤ upper ∧ 1002 * upper ≤ 1004 * scale := by",
            "  decide +kernel",
            f"end {name}",
            "",
        ]
    )
    return "\n".join(lines).encode()


def generate(dest):
    import hashlib

    dest.mkdir(parents=True, exist_ok=True)
    checks = []
    for q in (29, 1):
        env = envelope(q)
        peak = 0
        for hi, lo, a, b, c, d, e in product("01", repeat=7):
            w = hi + lo + "00000" + a + b + "1" + c + d + e
            name = f"Uniform2754EarlyQ{q}Case{w[:2] + w[7:]}"
            net = run(w, env)
            order = list(net.order())
            value = net.contract(order)
            if not (U <= value and 1002 * value <= 1004 * U):
                raise ValueError((name, value))
            peak = max(peak, value)
            data = encode(net, order, value, name)
            (dest / (name + ".lean")).write_bytes(data)
            checks.append(f"{hashlib.sha256(data).hexdigest()}  {name}.lean\n")
        print(
            q, peak, ceil(1002 * (peak - U) * 10**9, 1000 * U), "billionths", flush=True
        )
    return "".join(checks)


if __name__ == "__main__":
    import argparse
    from pathlib import Path

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    parser.add_argument(
        "--pin", action="store_true", help="update the pinned checksums"
    )
    args = parser.parse_args()
    manifest = Path(__file__).with_suffix(".sha256")
    checks = generate(args.out)
    if args.pin:
        manifest.write_text(checks)
    elif manifest.read_text() != checks:
        raise SystemExit("early contraction checksum mismatch")
