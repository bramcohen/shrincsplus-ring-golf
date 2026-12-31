"""Trim the unused annulus and count a full late regeneration."""
from collections import Counter
from math import comb
import re
import subprocess
import sys
from pathlib import Path

sys.path.insert(0,str(Path(__file__).resolve().parent))
from RimSharedGrid2752 import read_grid, packed


def loss(pair):
    a,b = pair
    return min(2,b) if a==0 else 3 if b<=2 else 4


def main():
    assert __debug__
    grid = read_grid("f8af04fdb19f10c2e060e0f0910785bbbad252a7",34)
    keep = {(label,c,h):v for (label,c,h),v in grid.items()
            if c+h+loss(tuple(map(int,label[1:3])))<=34}
    assert all(c+h>28 for l,c,h in grid if (l,c,h) not in keep)
    small = []
    for (_,c,h),v in keep.items():
        x,r = divmod(v,33048000**(34-c-h))
        assert not r
        small.append(x)
    print(len(grid),len(keep),packed(grid.values()),packed(keep.values()),packed(small))
    ref = "315d20a4c"
    files = subprocess.check_output(["git","ls-tree","-r","--name-only",ref,"src/"]).decode()
    jobs = Counter()
    keys = {}
    per_degree = Counter()
    with subprocess.Popen(["git","cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
        for path in files.splitlines():
            m = re.search(r"FusionLate34TrimBlock5(\d)(\d)At\d+N\d+Closed2752",path)
            if not m:
                continue
            pair = tuple(map(int,m.groups()))
            cat.stdin.write((ref+":"+path+"\n").encode())
            cat.stdin.flush()
            body = cat.stdout.read(int(cat.stdout.readline().split()[2])).decode()
            assert cat.stdout.read(1)==b"\n"
            patterns = re.findall(r"Pool.frontPattern (\d+)",body)
            offsets = re.findall(r"Direct.pass n w 56 Depot.table z\d+ (\d+)",body)
            assert len(patterns)==len(offsets)
            for p,s in zip(patterns,offsets):
                jobs[pair] += 1
                d = 34-loss(pair)-int(s)
                keys[p] = max(d,keys.get(p,0))
                for t in range(d+1):
                    per_degree[t] += (t+1)*(d-t+1)
    assert sum(jobs.values())==2530
    print(len(keys),sum(comb(d+2,2) for d in keys.values()),sum(per_degree.values()))
    print(sorted(jobs.items()))


if __name__=="__main__":
    main()
