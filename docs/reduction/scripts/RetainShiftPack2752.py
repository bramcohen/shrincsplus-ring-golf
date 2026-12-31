"""Verify shifted front roots and the radius-four rear budget."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainRearBridge2752 import fields
from Uniform2754WorkerThreeMenuGuide import invoice, window

B = 1 << 21


def advance(k, ms):
    for value in reversed(ms):
        prev = k
        k = (k*B+B-value-1)//(B-value)
        assert prev <= k and prev*B+k*value <= k*B
    return k


def run():
    k = 1024
    for d in reversed(range(4)):
        ms = [max(a,194*b)+b+max(c,194*e)+e for a,b,c,e in fields(d,4).values()]
        assert sum(ms) <= B
        k = advance(k, ms)
        print(d, sum(ms), advance(1024, ms), k)
    assert k == 16211 and k < 16384
    cases = set()
    for q in range(6,29):
        for d in range(4):
            for m in range(16):
                suffix = tuple(i for i in range(4) if d < i and m >> i & 1)
                for count in range(q+1):
                    for r in range(5):
                        for mu in range(r, r+min(r, max(count-r,0))+1):
                            for width in (256,512):
                                first = width-window(q,7-d,width)-2*q-count*((2<<d)-2)
                                left = max(0,first-mu*(2<<d))
                                assert left == max(0,max(first,0)-mu*(2<<d)) <= 512
                                right = tuple(max(0,invoice(q,29+i,q)-mu*(2<<i)) for i in suffix)
                                assert all(a<=512 for a in right)
                                cases.add((q,d,width,left,suffix,right))
    print(len(cases), "distinct shifted slot schedules")


if __name__ == "__main__":
    run()
