"""Price row-level Trim proofs against the exact old cell domains."""
import re
import subprocess


def git(*args):
    return subprocess.check_output(["git", *args]).decode()


def main():
    assert __debug__
    base = "c62a59a2c"
    files = [f for f in git("ls-tree","-r","--name-only",base,"src/").splitlines()
             if re.fullmatch(r"src/ShrinkTrimB\d+At\d+Slice2752\.lean",f)]
    old = new = cells = chunks = rows = total = 0
    for cut in (500,501,502,503,511,512,513,523,900):
        a,b = divmod(cut%100,10)
        loss = 0 if cut==900 else min(b,2) if a==0 else 3 if b<=2 else 4
        panel = git("show",f"{base}:src/ShrinkTrimB{cut}Panel2752.lean")
        target, N, count = re.search(r"theorem verified : Direct.panel (.*) (\d+) \(List.range (\d+)\)",panel).groups()
        assert int(N)==34-loss and int(count)==(6 if cut==900 else 35)
        seen = {}
        for file in sorted(f for f in files if f"TrimB{cut}At" in f):
            body = git("show",f"{base}:{file}")
            total += len(body.encode())
            old += sum(len(l.encode()) for l in body.splitlines(True)
                       if l.startswith(("theorem ","#print axioms ","  ")))
            for r,t,c,m in re.findall(r"theorem r(\d+) : Direct.row (.*) (\d+) (\d+) = true",body):
                assert target==t and r==c and int(m)==max(0,int(N)+1-int(c)) and r not in seen
                parts = re.findall(r"theorem r"+r+r"h(\d+) : Direct.cells (.*) (\d+) \[([\d, ]+)\] = true",body)
                seen[r] = []
                for start,u,i,hs in parts:
                    assert u==t and i==r and int(start)==len(seen[r])
                    seen[r].extend(map(int,hs.split(", ")))
                assert seen[r]==list(range(int(m)))
                chunks += len(parts)
                cells += int(m)
                rows += 1
                new += len(f"theorem r{r} : Direct.row {t} {r} {m} = true := by decide +kernel\n#print axioms r{r}\n".encode())
        assert set(seen)==set(map(str,range(int(count))))
    print(len(files),total,rows,chunks,cells,old,new,old-new)


if __name__=="__main__":
    main()
