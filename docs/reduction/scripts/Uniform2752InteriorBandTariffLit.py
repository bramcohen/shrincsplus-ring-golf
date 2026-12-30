"""A line-by-line Python copy of Uniform2752InteriorBandTariff.tariff (Lean), used
only to write literal tariffs that Lean then checks by `tariff TK q c = literal`.

Nat subtraction truncates at zero (`sub`). Run:
python3 -I -B Uniform2752InteriorBandTariffLit.py q c1 c2 ...   (prints Lean terms)
python3 -I -B Uniform2752InteriorBandTariffLit.py --module NAME OUT.lean q c1 c2 ...
"""
import sys

WEIGHT = 1208925819614629174706176
UNIT = 65536
B = 2048
COMMON = 6783000
SHAPE = [1, 2, 4, 8, 17, 42, 76, 250]
GROUPS = [0, 0, 0, 0, 1, 1, 2, 3]


def sub(a, b):
    return a - b if a >= b else 0


def cdiv(n, d):
    return (n + d - 1) // d


def W(w):
    return dict([(1, 2), (2, 129), (4, 65), (8, 33), (16, 17), (32, 9), (64, 5), (128, 3)]).get(w, 0)


def available(w, r):
    return W(w) if (w == r or w == 1) else sub(W(w), sub(r // w, 1))


def binom(n, k):
    acc = 1
    for i in range(k):
        acc = acc * sub(n, i) // (i + 1)
    return acc


def runs(xs):
    if not xs:
        return []
    x, rest = xs[0], runs(xs[1:])
    if rest:
        y, n = rest[0]
        if x == y:
            return [(y, n + 1)] + rest[1:]
        return [(x, 1)] + rest
    return [(x, 1)]


def cwr_aux(f, ts, k):
    if f == 0:
        return []
    if k == 0:
        return [[]]
    if not ts:
        return []
    t = ts[0]
    return [[t] + l for l in cwr_aux(f - 1, ts, k - 1)] + cwr_aux(f - 1, ts[1:], k)


def cwr(ts, k):
    return cwr_aux(len(ts) + k + 1, ts, k)


def onto(J, d):
    s = 0
    n = len(J)
    for a in range(2 ** n):
        subv = sum(x for p, x in enumerate(J) if (a >> p) & 1)
        cnt = sum(1 for p in range(n) if (a >> p) & 1)
        sign = 1 if (n - cnt) % 2 == 0 else -1
        s += sign * subv ** d
    return s


def small(d):
    if d == 0:
        return [([], 1)]
    out = []
    for k in range(d):
        for J in cwr([1, 2, 4, 8, 16, 32], k + 1):
            if all(n <= W(w) for w, n in runs(J)):
                out.append((J, max(0, onto(J, d))))
    return out


def possible(J, top):
    r = max(1, max(J, default=0)) if top == 0 else top
    p = 1
    for w, n in runs(J):
        p *= binom(available(w, r), n)
    return p


def choose(q, c, top, limit):
    def num(d):
        return sum(v * possible(J, top) * (q + 15) ** len(J) * B ** sub(d, len(J)) for J, v in small(d))
    best = (0, num(0), 1)
    for i in range(limit):
        d = i + 1
        n = num(d)
        den = (B * c) ** d
        if n * best[2] < best[1] * den:
            best = (d, n, den)
    return best[0]


def merge(le, f, xs, ys):
    out = []
    while True:
        if f == 0:
            return out + xs + ys
        if not xs:
            return out + ys
        if not ys:
            return out + xs
        f -= 1
        if le(xs[0], ys[0]):
            out.append(xs[0]); xs = xs[1:]
        else:
            out.append(ys[0]); ys = ys[1:]


def halve(xs):
    return xs[0::2], xs[1::2]


def msort(le, f, xs):
    if f == 0:
        return xs
    if len(xs) <= 1:
        return list(xs)
    a, b = halve(xs)
    return merge(le, len(xs), msort(le, f - 1, a), msort(le, f - 1, b))


def keyOf(j):
    return sum(5 ** c for c in j)


def code(w):
    return w.bit_length() - 1 if w > 0 else 0


def resolve(T):
    srt = msort(lambda x, y: keyOf([code(w) for w in x[0]]) <= keyOf([code(w) for w in y[0]]), 20, T)
    acc, last = [], None
    for kv in reversed(srt):
        key = keyOf([code(w) for w in kv[0]])
        if last is not None and last == key:
            acc = [kv] + acc[1:]
        else:
            acc = [kv] + acc
        last = key
    return acc


def leaf(q, T, Ks, left):
    d = choose(q, left, max(Ks, default=0), sub(4, len(Ks)))
    for J, a in small(d):
        T = [(J + Ks, min(WEIGHT, cdiv(a * WEIGHT, left ** d)))] + T
    return T


def split(q, f, T, Ks, left, w):
    if f == 0:
        return T
    f -= 1
    if left == 0 or len(Ks) == 4:
        return [(Ks, WEIGHT)] + T
    if w < 64:
        return leaf(q, T, Ks, left)
    acc = (T, False)
    for n in range(1 + min(W(w), sub(4, len(Ks)))):
        if acc[1]:
            continue
        acc = (split(q, f, acc[0], [w] * n + Ks, sub(left, n * w), w // 2), left <= n * w)
    return acc[0]


def polynomial(q, c):
    return resolve(split(q, 3, [], [], c, 128))


def takes(vs):
    if not vs:
        return [[]]
    return [[h] + t for h in range(vs[0] + 1) for t in takes(vs[1:])]


def parts(k):
    rs = runs(k)
    top = max(k, default=0)
    out = []
    for hs in takes([n for _, n in rs]):
        J = [x for (x, _), h in zip(rs, hs) for _ in range(h)]
        n = 1
        for (w, m), h in zip(rs, hs):
            n *= binom(sub(available(w, top), h), sub(m, h))
        out.append((J, n))
    return out


def removeAll(k, j):
    r = list(k)
    for x in j:
        if x in r:
            r.remove(x)
    return r


def groupItems(xs):
    out = []
    for x in xs:
        if out and out[-1][0][0] == x[0]:
            out[-1].append(x)
        else:
            out.append([x])
    return out


def radd(r, k, v):
    if any(p[0] == k for p in r):
        return [(k, p[1] + v) if p[0] == k else p for p in r]
    return r + [(k, v)]


def rget(r, k):
    for kk, v in r:
        if kk == k:
            return v
    return 0


def covers(v, w):
    return all(n <= rget(v, k) for k, n in w)


def keep(rows, p):
    if any(covers(v, p) for v in rows):
        return rows
    return [v for v in rows if not covers(p, v)] + [p]


def pack(lines):
    keys = []
    for r in lines:
        for k, _ in r:
            if k not in keys:
                keys.append(k)
    bound = 0
    for r in lines:
        bound = max(bound, sum(n * UNIT ** len(k) for k, n in r))
    shift = bound.bit_length()
    return (len(lines), shift, [(k, sum(rget(r, k) << (i * shift) for i, r in enumerate(lines))) for k in keys])


def tariff(q, c):
    T = polynomial(q, c)
    codes = [[code(w) for w in kv[0]] for kv in T]
    rows = [(kv[0], kv[1] * UNIT ** sub(4, len(kv[0]))) for kv in T]
    fees = []
    for cd, rw in zip(codes, rows):
        ps0 = parts(rw[0])
        n = ps0[0][1] if ps0 else 0
        a = rw[1] * n
        top = [x for x in cd if 6 <= x]
        sm = [x for x in cd if x < 6]
        if not sm:
            fees.append(((top, 0, 0), 12 * a))
        else:
            fees.extend(((top, w, len(sm)), a * (12 // len(sm))) for w in sm)
    items = []
    for cd, rw in zip(codes, rows):
        for J, n in parts(rw[0])[1:]:
            j = [code(x) for x in J]
            scale = 1
            for x in j:
                scale *= COMMON // (SHAPE[x] if x < len(SHAPE) else 1)
            items.append((keyOf(j), j, [GROUPS[x] if x < len(GROUPS) else 0 for x in removeAll(cd, j)],
                          scale * rw[1] * n))
    srt = msort(lambda x, y: x[0] <= y[0], 20, items)
    ps = []
    for g in groupItems(srt):
        r = []
        for it in g:
            r = radd(r, it[2], it[3])
        ps.append((len(g[0][1]) if g else 0, r))
    groups = []
    for i in range(4):
        rows_ = []
        for p in ps:
            if p[0] == i + 1:
                rows_ = keep(rows_, p[1])
        groups.append(rows_)
    return fees, [pack(g) for g in groups]


def lst(xs):
    return "[" + ", ".join(xs) + "]"


def nats(xs):
    return lst(str(x) for x in xs)


def lean(t):
    fees, cols = t
    f = lst("((%s, %d, %d), %d)" % (nats(top), w, n, a) for (top, w, n), a in fees)
    c = lst("⟨%d, %d, %s⟩" % (cnt, sh, lst("(%s, %d)" % (nats(k), v) for k, v in pairs)) for cnt, sh, pairs in cols)
    return "⟨%s, %s⟩" % (f, c)


HEAD = """import Uniform2752InteriorBandTariffCheck

/-! Literal tariffs of load %d at coverage %s, generated by
docs/reduction/scripts/Uniform2752InteriorBandTariffLit.py; each is checked
against `tariff TK %d c` (fees, and the columns as tuples). -/

namespace %s
open Uniform2752InteriorBandPrice Uniform2752InteriorBandTariff

def colKey (c : Column) : Nat × Nat × List (List Nat × Nat) := (c.count, c.shift, c.pairs)

theorem map_inj {α β : Type} {f : α → β} (h : ∀ a b, f a = f b → a = b) :
    ∀ {xs ys : List α}, xs.map f = ys.map f → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, e => by simp at e
  | _ :: _, [], e => by simp at e
  | x :: xs, y :: ys, e => by
    simp only [List.map_cons, List.cons.injEq] at e
    rw [h x y e.1, map_inj h e.2]

theorem of_parts {t u : Tariff} (hf : t.fees = u.fees) (hc : t.columns.map colKey = u.columns.map colKey) :
    t = u := by
  obtain ⟨f, cs⟩ := t
  obtain ⟨g, ds⟩ := u
  have inj : ∀ a b, colKey a = colKey b → a = b := by
    intro a b h
    obtain ⟨a1, a2, a3⟩ := a
    obtain ⟨b1, b2, b3⟩ := b
    simp only [colKey, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  simp only at hf hc
  rw [hf, map_inj inj hc]
"""


def module(name, q, cs):
    out = [HEAD % (q, ", ".join(map(str, cs)), q, name)]
    for c in cs:
        out.append("def L%d : Tariff := %s\n" % (c, lean(tariff(q, c))))
        out.append("theorem L%d_eq : tariff Uniform2752InteriorBandTariffCheck.TK %d %d = L%d :=\n"
                   "  of_parts (by decide +kernel) (by decide +kernel)\n" % (c, q, c, c))
    out.append("end %s\n" % name)
    return "\n".join(out)


if __name__ == "__main__":
    if sys.argv[1] == "--module":
        name, path, q = sys.argv[2], sys.argv[3], int(sys.argv[4])
        open(path, "w").write(module(name, q, [int(c) for c in sys.argv[5:]]))
    else:
        q = int(sys.argv[1])
        for c in map(int, sys.argv[2:]):
            print(c, lean(tariff(q, c)))
