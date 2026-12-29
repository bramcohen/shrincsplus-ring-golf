"""Count the surviving requests for the seven-step tariff without evaluating words."""
from pathlib import Path
from functools import cache
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuGuide import menu, code, invoice, window


def estimate(q, slot, roots, degree):
    levels = sorted(menu(slot, False, 2), reverse=True)

    @cache
    def minimum(i, r):
        if r <= 0:
            return 0
        if i == len(levels):
            return 1000
        v = levels[i]
        action = code(q, slot, v, r)
        if action == 1:
            return 1+min(minimum(i,r-t) for t in levels[i:])
        if action == 2:
            return min(j+minimum(i+1,r-v*j) for j in range((r+v-1)//v+1))
        return 0

    seen = set()
    @cache
    def visit(i, r, d):
        if r <= 0 or minimum(i,r)>d:
            return 0
        v = levels[i]
        a = code(q, slot, v, r)
        if not a:
            return 0
        seen.add((i,r,d))
        if a == 1:
            assert d>0
            return 1+sum(visit(i,r-t,d-1) for t in levels[i:])
        return 1+sum(visit(i+1,r-v*j,d-j) for j in range(1+min(d,(r+v-1)//v)))

    total = sum(visit(0,r,degree) for r in roots)
    merged = len({(i,r) for i,r,d in seen})
    assert merged <= len(seen) <= total
    return total, len(seen), merged


def run():
    for q in (6, 12, 20, 28):
        counts = [0,0,0]
        for slot in range(12):
            if slot==4:
                continue
            if slot<4:
                roots = {max(0,w-window(q,7-slot,w)-2*q-k*((2<<slot)-2))
                         for w in (256,512) for k in range(q+1)}
            else:
                roots = {invoice(q,25+slot,k) for k in (range(q+1) if slot>=10 else [q])}
            result = estimate(q,slot,roots,q)
            counts = [x+y for x,y in zip(counts,result)]
        print(q, *counts)


if __name__ == "__main__":
    run()
