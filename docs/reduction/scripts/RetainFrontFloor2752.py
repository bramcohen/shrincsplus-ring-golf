"""Check the entire parity interval of first roots against policy path support."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from Uniform2754WorkerThreeMenuGuide import code, window


def run():
    heights = [254,126,62,30,14,6,2]
    intervals = positions = narrow = 0
    for q in range(6,20):
        for d in range(4):
            @cache
            def live(i,r,n):
                if r<=0:
                    return True
                if i==len(heights):
                    return False
                v = heights[i]
                move = code(q,d,v,r)
                if move==1:
                    return n>0 and any(live(i,r-t,n-1) for t in heights[i:])
                if move==2:
                    return any(live(i+1,r-j*v,n-j) for j in range(n+1))
                return True

            for w in ([512,256] if q<=7 else [512]):
                max_root = w-window(q,7-d,w)-2*q
                min_root = max_root-q*((2<<d)-2)-min(q,8)*(2<<d)
                assert 0<min_root<=max_root<=512
                n = int(q<=7 and w==512)
                for r in range(min_root,max_root+1,2):
                    assert not live(0,r,n),(q,d,w,r,n)
                    positions += 1
                intervals += 1
                narrow += int(n==1)
    print(intervals, "intervals,", positions, "positions,", narrow, "degree-one exclusions")


if __name__ == "__main__":
    run()
