"""Inventory the paired Trim blocks and verify each support partition."""
import re
import subprocess
from collections import Counter

def git(*args):
    return subprocess.check_output(["git", *args])


def main():
    assert __debug__
    refs = ["c62a59a2c","315d20a4c","7c68225eb","6263f64d0","cae8a714ff"]
    blocks = {}
    for ref in refs:
        for line in git("ls-tree","-rl",ref,"src/").splitlines():
            m = re.search(rb"src/Uniform2754RimArithmeticFusion(?:Early|Late)34TrimBlock(\d+)At(\d+)N(\d+)Closed2752\.lean$",line)
            if m:
                cut, start, count = map(int, m.groups())
                blocks.setdefault((cut,start),(count,line.split()[2]))
    sizes = Counter()
    used = {}
    with subprocess.Popen(["git","cat-file","--batch"],stdin=subprocess.PIPE,stdout=subprocess.PIPE) as cat:
        for (cut,start),(n,oid) in sorted(blocks.items()):
            cat.stdin.write(oid+b"\n")
            cat.stdin.flush()
            data = cat.stdout.read(int(cat.stdout.readline().split()[2]))
            assert cat.stdout.read(1) == b"\n"
            lines = data.decode().splitlines(True)
            body = "".join(l for l in lines if l.startswith(("def ","theorem ","  Direct.","#print axioms ")))
            sizes["body"] += len(body.encode())
            sizes["files"] += len(data)
            keys = re.findall(r"Pool.frontPattern (\d+),right(\d+)",body)
            shifts = re.findall(r"Direct.pass n w \d+ Depot.table z\d+ (\d+)",body)
            assert n == len(shifts) == len(keys) and n in (2,4,6)
            assert all(a==b for a,b in keys)
            assert shifts == re.findall(r"Direct.single n w \d+ Depot.table z\d+ (\d+)",body)
            route = used.setdefault(cut,[])
            assert len(route)==start
            route.extend(a for a,b in keys)
            sizes[n] += 1
    for cut,keys in used.items():
        text = git("show",f"315d20a4c:src/Uniform2754RimArithmeticScaleAdaptiveCompact{cut}.lean").decode()
        claims = text.split("private def allClaims : List Certified := [")[1].split("]")[0]
        assert keys == re.findall(r"entry(\d+)",claims)
    print(len(blocks),sum(map(len,used.values())),sizes)


if __name__ == "__main__":
    main()
