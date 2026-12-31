"""Measure the ChainRim slot bodies and audit slice intervals."""
import re
import subprocess
from collections import Counter


def git(*args):
    return subprocess.check_output(["git",*args]).decode()


def main():
    assert __debug__
    ref = "315d20a4c"
    files = [f for f in git("ls-tree","-r","--name-only",ref,"src/").splitlines()
             if "ChainRimBinsU" in f]
    sizes = Counter()
    patterns = {}
    seen = set()
    for file in files:
        src = git("show",ref+":"+file)
        sizes["files"] += len(src.encode())
        for x,body in re.findall(r"namespace Slot(\d+)\n(.*?)end Slot\1\n",src,re.S):
            u,b,n,s,m = re.search(r"buildHistogram (\d+) (\d+) (\d+) (\d+) (\d+)",body).groups()
            k = re.search(r"def bucket : Bucket := ⟨(\d+),",body)[1]
            assert s==x and f"bucket.Good {u} {b} {n} {s} " in body
            assert (u,b,n,s) not in seen
            seen.add((u,b,n,s))
            assert f"fastRank {u} {b} {n} mask bins rows {k}" in body
            assert f"Nat.testBit {s} i.val" in body
            chunks = re.findall(r"theorem slice(\d+) : slice f (\d+) (\d+) = true",body)
            end = 0
            for label,a,c in chunks:
                assert label==a and int(a)==end
                end += int(c)
            assert end==int(m) and f"spectrum bins {m} = xyz.2.2" in body
            assert patterns.setdefault(b,(m,chunks))==(m,chunks)
            sizes["old"] += sum(len(l.encode()) for l in body.splitlines(True)
                               if l.startswith(("def ","theorem ","  ","#print ")))
            short = (f"def bucket := makeBucket {k} (eval% buildHistogram {u} {b} {n} {s} {m})\n"
                     f"theorem ready : bucket.Good {u} {b} {n} {s} := by\n"
                     f"  apply finish{b} <;> decide +kernel\n#print axioms ready\n")
            sizes["new"] += len(short.encode())
            sizes["slices"] += len(chunks)
            sizes["ranks"] += end
    assert len(seen)==sum(git("show",ref+":"+f).count("namespace Slot") for f in files)
    print(len(files),len(seen),sorted(sizes.items()))
    print(sorted((b,m,len(chunks)) for b,(m,chunks) in patterns.items()))


if __name__=="__main__":
    main()
