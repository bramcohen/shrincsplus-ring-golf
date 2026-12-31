"""Test a price cutoff or pooled front panels on the 6/5 rank, one-hot Walk bound."""
from collections import defaultdict
from pathlib import Path
import os
import shlex
import shutil
import subprocess
import sys
import tempfile

# Use the scripts tree indicated in WalkFrontPools2752.md.
sys.path.insert(0, str(Path(sys.argv[1]).resolve()))
import SourceHotCap2752 as H


def add(values):
    shift = min(e for m,e in values)
    z = sum(m << (e-shift) for m,e in values)
    return H.env.bill.source.bound(z << max(0,shift), 1 << max(0,-shift))


def pool(q, src, dst, cutoff, mode):
    assert mode in range(3)
    for _ in range(1+sum(q+1-c for c in range(6))):
        dst.write(src.readline())
    for _ in range(2):
        line = src.readline()
        dst.write(line)
        for _ in range(int(line)):
            dst.write(src.readline())
    groups = {}
    count = int(src.readline())
    for idx in range(count):
        c,r,d,n,t = map(int,src.readline().split())
        left = [tuple(map(int,src.readline().split())) for _ in range(n)]
        right = [tuple(map(int,src.readline().split())) for _ in range(t)]
        tag = min(x[1] for x in left) if mode == 2 else -1
        key = (c, int(r>0), d if mode == 1 else int(d>1)*2, idx if c<cutoff else tag)
        front,targets = groups.setdefault(key, ({},defaultdict(list)))
        for b,l,h,m,e in left:
            assert m >= 2**63
            front[b,l,h] = max(front.get((b,l,h),(-10**6,0)),(e,m))
        for k,a,b,o,s,m,e in right:
            targets[k,a,b,o,s].append((m,e))
    print(count,len(groups),file=sys.stderr,flush=True)
    print(len(groups),file=dst)
    for (c,r,d,idx),(front,targets) in groups.items():
        print(c,r,d,len(front),len(targets),file=dst)
        for (b,l,h),(e,m) in front.items():
            print(b,l,h,m,e,file=dst)
        for key,v in targets.items():
            print(*key,add(v),file=dst)
    shutil.copyfileobj(src,dst)


def price(q, src, dst, cutoff):
    dst.write(src.readline())
    for c in range(6):
        values = [tuple(map(int,src.readline().split())) for _ in range(q-c+1)]
        e,m = max(((e-8*i,m) for i,(m,e) in enumerate(values) if i>=cutoff and m),
                  default=(0,0))
        for i,(v,w) in enumerate(values):
            if i>=cutoff:
                v,w = m,e+8*i
            print(v,w,file=dst)
    shutil.copyfileobj(src,dst)


def main(q, cases):
    assert __debug__ and 6 <= q <= 28
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)/"panels.cpp"
        path.write_text(H.generate(True))
        exe = path.with_suffix("")
        compiler = shlex.split(os.environ.get("CXX","c++"))
        subprocess.run(compiler+["-O3","-std=c++20","-I",H.HERE,path,"-o",exe],check=True)
        with tempfile.TemporaryFile("w+",encoding="ascii") as src:
            H.env.bill.source.output(q,src)
            for case in cases:
                src.seek(0)
                with tempfile.TemporaryFile("w+",encoding="ascii") as dst:
                    if "," in case:
                        cutoff,mode = map(int,case.split(","))
                        pool(q,src,dst,cutoff,mode)
                    else:
                        cutoff,mode = int(case),[6,5]
                        price(q,src,dst,cutoff)
                    dst.seek(0)
                    run = subprocess.run([exe,"6","5","1"],stdin=dst,
                                         stdout=subprocess.PIPE,check=True)
                    H.env.report(q,cutoff,mode,run.stdout)


if __name__ == "__main__":
    main(int(sys.argv[2]),sys.argv[3:])
