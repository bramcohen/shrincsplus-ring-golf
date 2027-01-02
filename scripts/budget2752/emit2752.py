"""Emit the Lean data module of one 2,752 lower tree (src/Uniform2752Trees.lean ht0/ht1/ht2) as a
`Uniform2752.ChildRepair.CertL` with offset groups at the linear nodes.

usage: python3 -I -B emit2752.py TREE NGROUPS OUT.lean
Every table is built from scratch by tables2752.py: leaves `tip`, classic nodes the least `lev`
cells, linear nodes the upper-hull lines of the child grid with NGROUPS offset groups (consecutive
hull lines). Each group has the offset `k s = min(16, least slack of its lines at grid point s)`,
`k 0 = k 1 = 0`, and the least base and overhead passing the exact `fitsK`. Only lines used by a
row are kept; groups are then recomputed on the kept lines. One row per run of equal amounts, with
the line of least bill at the run's last index; `extra = 0`. Every check is replayed here before
writing; the kernel replays them again in the module."""
import re, sys, time
sys.path.insert(0, '.')
import tables2752 as T
from shapes2752 import HT

WT = [1, 2, 2]  # leaf calls of HT0 / HT1 / HT2
S, ZN = T.S, T.ZN


def kfun(kk):
    return lambda s: kk[s] if s < len(kk) else 0


def group_data(lines, gl, G, m, C, ex):
    kk = [0, 0] + [min(16, min((lines[i][0] + p*lines[i][1] - g*lines[i][2]) // (lines[i][1]*m)
                               for i in gl)) for p, g in G]
    while len(kk) > 2 and kk[-1] == 0:
        kk.pop()
    k = kfun(kk)
    assert all(T.check_line(lines[i], G, m, k) for i in gl)
    H, b = min((T.least_H(ex, m, C, b, k), b) for b in range(1, 17))
    return (b, kk, H)


def sheet(lines, ds, m, n):
    y, used = [S], []
    for t in range(1, n + 1):
        v, ix = min((T.bill_amount(l, m, t, d), i) for i, (l, d) in enumerate(zip(lines, ds)))
        y.append(max(v, y[-1]))
    return y


KLINES = 32  # lines kept per linear node (the committed 2,753 nodes keep at most 33)


def select(lines, ds, m, n, K=KLINES):
    """Indices of at most K lines: the full envelope's line at geometric points of 1..n, then
    greedily the full envelope's line where the subset's table is worst relative to the full one."""
    best = [min((T.bill_amount(l, m, t, d), i) for i, (l, d) in enumerate(zip(lines, ds)))
            for t in range(1, n + 1)]
    pick = []
    for j in range(K // 2):
        t = round(n ** (j / max(1, K // 2 - 1)))
        i = best[min(n, max(1, t)) - 1][1]
        if i not in pick:
            pick.append(i)
    cur = [min(T.bill_amount(lines[i], m, t, ds[i]) for i in pick) for t in range(1, n + 1)]
    while len(pick) < min(K, len(set(b[1] for b in best))):
        t = max(range(n), key=lambda t: cur[t] * 10**6 // best[t][0])
        i = best[t][1]
        if i in pick:
            break
        pick.append(i)
        cur = [min(c, T.bill_amount(lines[i], m, tt + 1, ds[i])) for tt, c in enumerate(cur)]
    return sorted(pick)


def rows_of(y, lines, ds, m):
    n, rows, t = len(y) - 1, [], 1
    while t <= n:
        L = t
        while L + 1 <= n and y[L + 1] == y[t]:
            L += 1
        v, ix = min((T.bill_amount(l, m, L, d), i) for i, (l, d) in enumerate(zip(lines, ds)))
        assert v <= y[t] <= 2**96
        rows.append((L, y[t], ix))
        t = L + 1
    return rows


def linear_cert(m, C, n, A, B, ng):
    G = T.grid(ZN, C, A, B)
    lines = T.hull_lines(G)
    ex = T.Excess(m, C, 16 + 17)
    size = -(-len(lines) // ng)
    groups = [list(range(i, min(i + size, len(lines)))) for i in range(0, len(lines), size)]
    gd = [group_data(lines, gl, G, m, C, ex) for gl in groups]
    ds = [0] * len(lines)
    for g, gl in zip(gd, groups):
        for i in gl:
            ds[i] = g[2]
    used = select(lines, ds, m, n)
    # keep the selected lines only, regroup on them
    keep = {i: j for j, i in enumerate(used)}
    lines2 = [lines[i] for i in used]
    groups2 = [[keep[i] for i in gl if i in keep] for gl in groups]
    groups2 = [g for g in groups2 if g]
    gd2 = [group_data(lines2, gl, G, m, C, ex) for gl in groups2]
    ds2, gx = [0] * len(lines2), [0] * len(lines2)
    for gi, (g, gl) in enumerate(zip(gd2, groups2)):
        for i in gl:
            ds2[i], gx[i] = g[2], gi
    y2 = sheet(lines2, ds2, m, n)
    rows = rows_of(y2, lines2, ds2, m)
    # replay rowsOKd
    p, yy = 0, S
    for L, amt, ix in rows:
        assert p < L and yy <= amt and amt <= 2**96 and ix < len(lines2)
        l, d = lines2[ix], ds2[ix]
        assert l[0]*S + l[1]*m*(L*S + d) <= amt*l[2]*S
        p, yy = L, amt
    assert p == n
    return y2, dict(groups=gd2, lines=lines2, gx=gx, rows=rows, nlines=len(lines))


def linear_cert0(m, C, n, A, B):
    """No offsets: one base and overhead from main's `fits` (the kernel's fast path), all lines."""
    G = T.grid(ZN, C, A, B)
    lines = T.hull_lines(G)
    assert all(T.check_line(l, G) for l in lines)
    d, b = min((T.least_d_fits(m, C, b), b) for b in range(1, 17))
    ds = [d] * len(lines)
    used = select(lines, ds, m, n)
    lines2 = [lines[i] for i in used]
    ds2 = [d] * len(lines2)
    y2 = sheet(lines2, ds2, m, n)
    rows = rows_of(y2, lines2, ds2, m)
    p, yy = 0, S
    for L, amt, ix in rows:
        assert p < L and yy <= amt and amt <= 2**96 and ix < len(lines2)
        l = lines2[ix]
        assert l[0]*S + l[1]*m*(L*S + d) <= amt*l[2]*S
        p, yy = L, amt
    assert p == n
    return y2, dict(base=b, d=d, lines=lines2, rows=rows, nlines=len(lines))


def lst(xs):
    return '[' + ', '.join(str(x) for x in xs) + ']'


def emit(tree, ng, out, root=None, wt=None):
    t0 = time.time()
    wt = WT[tree] if wt is None else wt
    root = HT[tree] if root is None else root
    memo, nodes = {}, []   # id -> (index, table)
    decl = []

    def go(t):
        if id(t) in memo:
            return memo[id(t)]
        if t[0] == 'leaf':
            y = T.tip(t[1], wt, ZN)
            k = len(nodes)
            decl.append((k, 'tip', f'noncomputable def t{k} : List ℕ := {lst(y)}\n'
                                   f'noncomputable def c{k} : CertL := .tip {t[1]} t{k}', None))
        else:
            m, C, n, a, b = t[1:]
            ka, A = go(a)
            kb, B = go(b)
            k = len(nodes)
            if m in (1, 4, 8, 16):
                bb = m.bit_length() - 1
                vs = T.lev_least(ZN, bb, C, A, B, n)
                assert T.lev(ZN, bb, C, A, B, vs)
                y = T.full(200, vs)
                assert len(y) > n
                decl.append((k, 'classic', f'noncomputable def raw{k} : List ℕ := {lst(vs)}\n'
                             f'noncomputable def c{k} : CertL := .classic {bb} {C} {n} raw{k} c{ka} c{kb}', (ka, kb)))
                print(k, 'classic', m, C, n, len(vs), round(time.time() - t0, 1), flush=True)
            elif ng == 0:
                y, d = linear_cert0(m, C, n, A, B)
                ls = ', '.join(f'⟨{l[0]}, {l[1]}, {l[2]}⟩' for l in d['lines'])
                rs = ', '.join(f'⟨{L}, {a_}, {i}⟩' for L, a_, i in d['rows'])
                decl.append((k, 'linear',
                             f'noncomputable def ls{k} : List Line := [{ls}]\n'
                             f'noncomputable def rows{k} : List PrefixRow := [{rs}]\n'
                             f'noncomputable def c{k} : CertL := .linear {m} {C} {n} {d["base"]} 0 {d["d"]} [] ls{k} '
                             f'(List.replicate ls{k}.length {d["d"]}) rows{k} c{ka} c{kb}', (ka, kb)))
                print(k, 'linear0', m, C, n, 'hull', d['nlines'], 'kept', len(d['lines']), 'base', d['base'],
                      'rows', len(d['rows']), round(time.time() - t0, 1), flush=True)
            else:
                y, d = linear_cert(m, C, n, A, B, ng)
                gs = ', '.join(f'({b_}, {lst(kk)}, {H})' for b_, kk, H in d['groups'])
                ls = ', '.join(f'⟨{l[0]}, {l[1]}, {l[2]}⟩' for l in d['lines'])
                rs = ', '.join(f'⟨{L}, {a_}, {i}⟩' for L, a_, i in d['rows'])
                decl.append((k, 'linear',
                             f'noncomputable def g{k} : List Grp := [{gs}]\n'
                             f'noncomputable def ls{k} : List Line := [{ls}]\n'
                             f'noncomputable def gx{k} : List ℕ := {lst(d["gx"])}\n'
                             f'noncomputable def rows{k} : List PrefixRow := [{rs}]\n'
                             f'noncomputable def c{k} : CertL := .lineG {m} {C} {n} 0 g{k} ls{k} gx{k} rows{k} c{ka} c{kb}',
                             (ka, kb)))
                print(k, 'linear', m, C, n, 'hull', d['nlines'], 'kept', len(d['lines']),
                      'groups', len(d['groups']), 'rows', len(d['rows']), round(time.time() - t0, 1), flush=True)
        nodes.append(y)
        memo[id(t)] = (k, y)
        return memo[id(t)]

    m, C, n, a, b = root[1:]
    ka, A = go(a)
    kb, B = go(b)
    return wt, decl, (m, C, n, ka, kb), A, B


HEAD = '''import Uniform2752ChildRepairLines

/-!
Generated by scripts/budget2752/emit2752.py; do not edit by hand.

Child tables of the 2,752 lower tree `Uniform2752.Trees.ht{tree}` (leaf weight {wt}), part {part} of {nparts}, as a
`Uniform2752.ChildRepair.CertL`. Linear nodes use at most {ng} offset groups. Each node is checked by
`decide +kernel`; `CertL.sound` gives the `Table` of each child of the root join
`join {m} {C} {n}`: `childL`, `childR`, with `shape_eq` tying them to `ht{tree}`. The root join
itself is priced by its root bill, not here.

These tables are proved with no hypothesis beyond `1 ≤ z` and `z * S ≤ zn`. Two assumptions remain
in the strict budget they feed (`scripts/budget2752/README.md`):
* the FS reserve 96, which bounds the extra calls per visit (open until the 2,752 signer image's
  count is known);
* `ZR` and the slot weights, kept from 2,753.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Uniform2752.ChildRepair.Low2752T{tree}
open Uniform2752.Reuse Uniform2752.ChildRepair
noncomputable section

def zn : ℕ := {zn}
'''


BIG = 1000  # a linear node with n >= BIG ends a module


def write(tree, ng, out):
    """out is a prefix: writes out + 'P<j>.lean' for j = 1, 2, ...; module names follow the file names."""
    wt, decl, (m, C, n, ka, kb), A, B = emit(tree, ng, out)
    base = out.rsplit('/', 1)[-1]
    tail = TAIL.format(tree=tree, wt=wt, m=m, C=C, n=n, ka=ka, kb=kb)
    nparts = write_parts(f'Low2752T{tree}', HEAD.format(tree=tree, wt=wt, ng=ng, m=m, C=C, n=n, zn=ZN,
                         part='{part}', nparts='{nparts}'), wt, ng, decl, base, out, tail)
    import root2752 as R
    f, bill = R.low_fee(tree, m, C, A, B)
    srj = R.SR[tree + 1]
    assert (bill[-1] + 2**40 + 1) * 10**10 <= R.power(R.ZA, 16, f, 0) * srj
    assert (bill[-1] + 2**40 + 1) * 10**10 > R.power(R.ZA, 16, f - 1, 0) * srj
    J = ', '.join(map(str, bill))
    cert = 'Cert' if ng == 0 else 'CertL'
    open(f'{out}Root.lean', 'w').write(ROOT.format(tree=tree, base=base, last=nparts, m=m, C=C, n=n,
        ka=ka, kb=kb, J=J, R=bill[-1], f=f, sr=srj, j=tree + 1, za=R.ZA, cert=cert))
    print('tree', tree, 'groups', ng, 'parts', nparts, 'fee', f, flush=True)


def write_parts(ns, head, wt, ng, decl, base, out, tail, big=None):
    """Split the node declarations into modules ending at each big linear node; returns the count."""
    big = BIG if big is None else big
    parts, cur = [], []
    for k, kind, body, ch in decl:
        cur.append((k, kind, body, ch))
        if kind == 'linear' and int(re.search(r'\.(?:lineG|linear) (\d+) (\d+) (\d+)', body).group(3)) >= big:
            parts.append(cur); cur = []
    if cur:
        parts.append(cur)
    for j, part in enumerate(parts, 1):
        imp = 'Uniform2752ChildRepairLines' if j == 1 else f'{base}P{j-1}'
        res = [head.replace('{part}', str(j)).replace('{nparts}', str(len(parts))).replace(
            'import Uniform2752ChildRepairLines', f'import {imp}')]
        if j > 1:
            res = [r.replace(f'def zn : ℕ := {ZN}\n', '') for r in res]
        for k, kind, body, ch in part:
            res.append(body)
            res.append(f'theorem ok{k} : c{k}.check zn {wt} = true := by decide +kernel')
            if kind == 'tip':
                res.append(f'theorem all{k} : c{k}.OK zn {wt} := ok{k}\n')
            elif kind == 'classic':
                res.append(f'theorem all{k} : c{k}.OK zn {wt} := ⟨ok{k}, all{ch[0]}, all{ch[1]}⟩\n')
            else:
                res.append(f'theorem ln{k} : c{k}.checkLines zn = true := by decide +kernel')
                res.append(f'theorem rw{k} : c{k}.checkRows = true := by decide +kernel')
                res.append(f'theorem all{k} : c{k}.OK zn {wt} := ⟨ok{k}, ln{k}, rw{k}, all{ch[0]}, all{ch[1]}⟩\n')
        if j == len(parts):
            res.append(tail)
        else:
            res.append(f'end\nend Uniform2752.ChildRepair.{ns}\n')
        text = '\n'.join(res)
        if ng == 0:
            text = (text.replace('CertL', 'Cert').replace('import Uniform2752ChildRepairLines', 'import Uniform2752ChildRepairTree')
                    .replace('Linear nodes use at most 0 offset groups.', 'Linear nodes have no offset (`Cert.linear` with `ks = []`, main\'s `fits`).'))
        open(f'{out}P{j}.lean', 'w').write(text)
    return len(parts)


ROOT = '''import {base}P{last}
import Uniform2754ChainServiceNewJoint

/-!
Generated by scripts/budget2752/emit2752.py; do not edit by hand.

The root bill of the 2,752 lower tree `Uniform2752.Trees.ht{tree}`: the root join
`join {m} {C} {n}` of the two child tables of `{base}P{last}` (`childL`, `childR`).
* `J`: the bill `⟨b, C, B, yn, yu, E0, E1, R0, R⟩` (`Uniform2753.Service.Fee.Ordinary.Bill`, modulus `b + 1 = {m}`).
* `root`: `checkBill za zn J A D = true` on the child tables, with `za = zn - 24`
  (`checkBill_ok` is its soundness, as the 2,753 lower roots use it).
* `fee`: `(R + 2^40 + 1) * 10^10 ≤ pwL za 16 {f} * {sr}`, the fee `{f}` at the strict offer
  `Uniform2752.Bridge.strict.SR {j}`; `fee_least`: `{f} - 1` fails, so `{f}` is the least fee on these tables.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Uniform2752.ChildRepair.Low2752T{tree}
open Uniform2752.Reuse Uniform2752.ChildRepair
noncomputable section

def za : ℕ := {za}

theorem za_eq : za + 24 = zn := by decide +kernel

noncomputable def J : Uniform2753.Service.Fee.Ordinary.Bill := ⟨{J}⟩

theorem root : Uniform2753.Service.Fee.Ordinary.checkBill za zn J c{ka}.table c{kb}.table = true := by
  decide +kernel

theorem modulus : J.b + 1 = {m} := rfl

theorem fee : ({R} + 1099511627777) * 10^10 ≤ Alias29.SearchCost.pwL za 16 {f} * {sr} := by
  decide +kernel

theorem fee_least : ¬ (({R} + 1099511627777) * 10^10 ≤ Alias29.SearchCost.pwL za 16 ({f} - 1) * {sr}) := by
  decide +kernel

#print axioms root
#print axioms fee
#print axioms fee_least

end
end Uniform2752.ChildRepair.Low2752T{tree}
'''


TAIL = '''/-- The root of `ht{tree}` joins the two certified children. -/
theorem shape_eq : Uniform2752.Trees.ht{tree} = .join {m} {C} {n} c{ka}.shape c{kb}.shape := rfl

/-- The table of the left child of the root of `ht{tree}`. -/
theorem childL (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z {wt} c{ka}.shape c{ka}.table :=
  CertL.sound hz hn c{ka} all{ka}

/-- The table of the right child of the root of `ht{tree}`. -/
theorem childR (z : ℝ) (hz : 1 ≤ z) (hn : z * Alias29.SearchCost.S ≤ zn) :
    Table z {wt} c{kb}.shape c{kb}.table :=
  CertL.sound hz hn c{kb} all{kb}

#print axioms shape_eq
#print axioms childL
#print axioms childR

end
end Uniform2752.ChildRepair.Low2752T{tree}
'''


if __name__ == '__main__':
    write(int(sys.argv[1]), int(sys.argv[2]), sys.argv[3])
