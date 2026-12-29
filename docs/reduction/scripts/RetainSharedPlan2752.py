"""Make optional shared plans for a Walk load from the policy and allowed roots."""
from functools import cache
from pathlib import Path
import argparse
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuGuide import code, invoice, menu, window


def roots(q, slot):
    if slot < 4:
        return {max(0, w-window(q, 7-slot, w)-2*q-k*((2 << slot)-2)-mu*(2 << slot))
                for w in (256, 512) for k in range(q+1) for mu in range(min(k, 8)+1)}
    if slot < 8:
        return {max(0, invoice(q, slot+25, q) - mu*(2 << (slot-4)))
                for mu in range(min(q, 8)+1)}
    return {invoice(q, slot+25, k) for k in range(q+1)} | {0}


def packed(q, slot, degree):
    levels = sorted(menu(slot, False, 2), reverse=True)

    @cache
    def live(i, r, d):
        if r <= 0:
            return True
        if i == len(levels):
            return False
        v = levels[i]
        option = code(q, slot, v, r)
        if option == 1:
            return d > 0 and any(live(i, r-t, d-1) for t in levels[i:])
        if option == 2:
            return any(live(i+1, r-v*j, d-j) for j in range(min(d, (r+v-1)//v)+1))
        return True

    need = [dict() for _ in levels]

    def children(i, r, d):
        v = levels[i]
        if code(q, slot, v, r) == 1:
            assert d > 0
            return ((i, r-t, d-1) for t in levels[i:])
        return ((i+1, r-j*v, d-j) for j in range(min(d, (r+v-1)//v)+1))

    def leaf(i, r, d):
        return r <= 0 or not live(i, r, d) or code(q, slot, levels[i], r) == 0

    def visit(i, r, d):
        if leaf(i, r, d) or d <= need[i].get(r, -1):
            return
        need[i][r] = d
        for child in children(i, r, d):
            visit(*child)

    for r in roots(q, slot):
        visit(0, r, degree)
    plan = []
    prev = {}
    for i in reversed(range(len(levels))):
        cur = {}
        word = 0
        for r, d in sorted(need[i].items()):
            for j, s, n in children(i, r, d):
                known = cur if j == i else prev
                assert leaf(j, s, n) or known.get(s, -1) >= n
            assert 1 <= r <= 512 and d <= degree <= 31
            word |= ((r-1) + 512*d) << (14*len(cur))
            cur[r] = d
        plan.append((len(cur), word))
        prev = cur
    assert all(leaf(0, r, degree) or prev.get(r, -1) >= degree for r in roots(q, slot))
    return plan[::-1]


def emit_lean(q):
    source = Path(__file__).resolve().parents[3] / "src" / "RetainThresholds2752.lean"
    ns = next(line for line in source.read_text().splitlines() if line.startswith("namespace ")) + ".Terminal"
    print("import RetainThresholds2752\n")
    print(ns)
    print(f"namespace Plans{q}")
    print("set_option autoImplicit false\n")
    for d in sorted({q, min(q, 12)}):
        print(f"def book{d} : Nat → WarmAction2752.Plan")
        for j in range(12):
            if j != 4:
                print(f"  | {j} => {packed(q, j, d)}")
        print("  | _ => []\n")
    print("def fetch (d : Nat) : Nat → WarmAction2752.Plan :=")
    for d in sorted({q, min(q, 12)}):
        print(f"  if d = {d} then book{d} else")
    print("  fun _ => []\n")
    print("def hints : ReaderHints where")
    print("  front := fun _ _ _ _ _ d _ s => fetch d s.j")
    print("  rear := fun _ _ _ d s => fetch d s.j")
    print("  four := fun _ _ _ d i => fetch d (8+i.val)\n")
    print(f"theorem score (i : Fin 3) : replayScore {q-1} i =")
    print(f"    floorScore hints (loadCuts highCuts {q-1}) {q-1} i :=")
    print(f"  replayScore_eq hints {q-1} i\n")
    print(f"end Plans{q}")
    print("end " + ns.split()[1])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("q", type=int, choices=range(6, 29))
    parser.add_argument("--degree", type=int, choices=range(32))
    parser.add_argument("--show", action="store_true")
    parser.add_argument("--lean", action="store_true", help="emit one Lean reader book")
    args = parser.parse_args()
    if args.lean:
        if args.degree is not None or args.show:
            parser.error("--lean uses both standard degrees and the complete plan")
        return emit_lean(args.q)
    q = args.q
    degree = q if args.degree is None else args.degree
    for slot in range(12):
        if slot == 4:
            continue
        plan = packed(q, slot, degree)
        if args.show:
            print(slot, plan)
        else:
            print(slot, len(roots(q, slot)), sum(n for n, _ in plan), max(n for n, _ in plan))


if __name__ == "__main__":
    main()
