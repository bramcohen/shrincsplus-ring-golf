"""Static audit of W23 ScalarSplit and exact selector evaluation on its cells."""
from collections import Counter
from functools import cache
from math import comb
from pathlib import Path
import re
import subprocess

BASE = "1c37db3f2295bb15074ce1b23556db22157264b1"
PLAN = "16c189109047fdb624c0393bff3dd8b29800af67"
PREFIX = "src/Uniform2752FinalPProduct"


def read(rev, path):
    return subprocess.check_output(["git", "show", rev+":"+path],
                                   cwd=Path(__file__).resolve().parents[3]).decode()


def flat(s):
    return " ".join(s.split())


def source(name):
    return read(BASE, PREFIX+name+".lean")


def joins(plan):
    scalar = source("ScalarV2")
    build = source("FullLowBuild")
    assert "(List.range (q + 1)).all (checkRowStep fullLow u b q curT nextT)" in scalar
    assert "checkRowStep fl u b q cur next k = true" in plan
    assert "checkBlockStep fl q u b cur next = true" in plan
    assert "radiusBlock fl q u T R j = true" in plan
    assert "checkCellRadii fl q u T R = true" in plan
    orig = scalar.split("def checkCellRadii ")[1].split("fun b =>")[1].split("/--")[0]
    for x, y in [("fullLow","fl"), ("valT","T"), ("cellRad","R"), ("k'","k")]:
        orig = orig.replace(x,y)
    proposed = plan.split("def radiusBlock ")[1].split("Bool :=")[1].split("theorem")[0]
    assert re.sub(r"\s","",orig) == re.sub(r"\s","",proposed)
    assert "if i + j == m then selPairInt p d_rate N w i j else 0) (N - w + 1)) (w + 1)" in scalar
    assert "if i ≤ m ∧ m-i ≤ N-w then selPairInt p d N w i (m-i) else 0) (w+1)" in flat(plan)
    assert "d_rate ^ w * 100 ^ w * 111 ^ (N - w)" in scalar
    assert "fastChoose (N - w) j * p ^ j * d_rate ^ (N - w - j)" in scalar
    assert "fastChoose w i * 4 ^ i" in scalar
    assert "List.all_eq_true.mpr fun b hb => hblk b (List.mem_range.mp hb)" in build
    bank = read(BASE, "src/Uniform2754SmallBank.lean")
    assert "def num (u b : ℕ) := if b=0 then 0 else if b≤2 then u else" in bank
    assert "def den (u b : ℕ) := if b≤2 then u-1 else" in bank
    assert "if b=3 then 2*u-1 else if b=4 then 32*u-31 else 1" in bank
    assert "if b=3 then 2*(u-1) else if b=4 then 32*(u-1) else 1" in bank


@cache
def selector(n, u, b):
    p = [0,u,u,2*u-1,32*u-31,1,1,1,1,1,1][b]
    d = [u-1,u-1,u-1,2*(u-1),32*(u-1),1,1,1,1,1,1][b]
    candidates = tests = matches = 0
    for w in range(n+1):
        pairs = [[d**w*100**w*111**(n-w)*comb(w,i)*4**i*comb(n-w,j)*p**j*d**(n-w-j)
                  for j in range(n-w+1)] for i in range(w+1)]
        for m in range(n+1):
            old = new = 0
            for i, row in enumerate(pairs):
                for j, x in enumerate(row):
                    candidates += 1
                    if i+j == m:
                        old += x
                tests += 1
                if i <= m and m-i <= n-w:
                    new += row[m-i]
                    matches += 1
            assert old == new, (n,u,b,w,m)
    return candidates, tests, matches


def cell(text, q, u):
    key = f"{q}_{u}"
    t = "valT_"+key
    r = f"Cell{key}.rad{key}"
    root = "(fun _ => 0)" if q == 8 else f"Cell{key}.scalar0_{key}"
    data = text.split("def "+t+" ")[1].split("theorem seed_ok_")[0]
    assert len(re.findall(r"0x[0-9a-fA-F]+", data)) == 12*(q+1)
    body = flat(text)
    def check(name, prop):
        term = f"theorem {name}_ok_{key} : {prop} = true := by decide +kernel"
        assert term in body, term
    check("seed", f"((List.range ({q} + 1)).all fun k' => natLeBool (Uniform2754.ChainGuard.seed k' ({q} - k')) ({t} 11 k'))")
    check("root", f"((List.range ({q} + 1)).all fun k' => if natLeBool 9 k' then natLeBool ({t} 0 k') ({root} k') else true)")
    check("rad", f"checkCellRadii fullLow {q} {u} {t} {r}")
    assert (f"theorem cellScalar_ok_{key} : checkCellScalar fullLow {q} {u} {t} {root} {r} = true := "
            f"cellScalar_of_parts seed_ok_{key} blk_all_ok_{key} root_ok_{key} rad_ok_{key}") in body
    alls = (f"theorem blk_all_ok_{key} (b : ℕ) (hb : b < 11) : checkBlockStep fullLow {q} {u} b "
            f"({t} b) ({t} (b + 1)) = true := by interval_cases b")
    stats = Counter()
    for b in range(11):
        check(f"blk{b}", f"checkBlockStep fullLow {q} {u} {b} ({t} {b}) ({t} {b+1})")
        alls += f" · exact blk{b}_ok_{key}"
        bounds = [0,2,5,10,q+1] if q >= 10 else [0,q+1]
        ks = [lo+j for lo,hi in zip(bounds,bounds[1:]) for j in range(hi-lo)]
        assert ks == list(range(q+1))
        for k in ks:
            n = q-k
            old, new, matches = selector(n,u,b)
            if q == 27 and k == 0:
                assert (old,new,matches) == (113680,11368,4060)
            stats.update(rows=1, dot=(q+1)*(n+1)**2, pairs=old, diagonal=new)
            if k <= min(8,q):
                for m in range(n+1):
                    stats.update(radius=1,rdot=k+m+1)
    assert alls in body
    assert (f"theorem scalarRootBound_{key} " in body) == (q != 8)
    assert f"theorem fullRadius_{key} " in body
    assert f"cellScalar_ok_{key} hb s hk8" in body
    for name in ["cellScalar_ok", "fullRadius", "scalarRootBound"]:
        assert (f"#print axioms {name}_{key}" in body) == (q != 8 or name != "scalarRootBound")
    if q != 8:
        assert f"(cellScalar_ok_{key} : checkCellScalar fullLow {q} (Event.width" in body
    return stats


def main():
    plan = read(PLAN, "docs/reduction/ScalarSplit2752.md")
    joins(plan)
    for suffix in "CE":
        text = source("ScalarCells"+suffix)
        cells = re.findall(r"^def valT_(\d+)_(\d+) ", text, re.M)
        assert len(cells) == 8 and text.count("decide +kernel") == 112
        assert suffix+" has "+", ".join(q+"_"+u for q,u in cells) in flat(plan)
        lines = [i for i, line in enumerate(text.splitlines(), 1)
                 if re.match(rf"^(?:def valT|theorem (?:seed_ok|blk0_ok|rad_ok|cellScalar_ok))_{cells[-1][0]}_16 ", line)]
        assert lines == ([5100,6098,6103,6157,6162] if suffix == "C" else [5365,6399,6404,6458,6463])
        total = Counter()
        for q,u in cells:
            stats = cell(text, int(q), int(u))
            total += stats
            print(q,u,dict(stats))
        for label, row in [(suffix,total),(suffix+" last cell "+q+"_"+u,stats)]:
            values = [row[k] for k in ("rows","dot","pairs","radius","rdot")]
            assert "| "+label+" | "+" | ".join(map(str,values))+" |" in plan
        print(suffix,dict(total))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    main()
