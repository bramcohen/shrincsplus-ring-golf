"""Compare old record keys and both search trees on the projected route."""
import re
import subprocess


def read(name):
    return subprocess.check_output(["git","show",
        "315d20a4c:src/Uniform2754RimArithmeticReduced"+name+".lean"]).decode()


def main():
    assert __debug__
    trees = []
    keys = []
    for label,names,book in [
            ("Bank",["Rank"+str(i) for i in range(4)]+["Bank"+str(i) for i in range(4,8)],"Book"),
            ("Stripe",["Packed"+str(i) for i in range(6)],"StripeBook")]:
        record = {}
        size = old = slim = 0
        for name in names:
            data = read(name)
            size += len(data.encode())
            body = [line for line in data.splitlines(True) if line.startswith("def ")]
            old += sum(len(line.encode()) for line in body)
            assert len(body)%2==0
            for a,b in zip(body[::2],body[1::2]):
                r,p,n = re.match(r"def r(\w+) : Record := ⟨frontPattern (\d+), (\d+),",a).groups()
                assert r.startswith(label) and r not in record
                assert b==f"def b{r} : {{r : Record // Good r}} := ⟨r{r},sound (quickRanks_eq r{r}.p) (by decide +kernel)⟩\n"
                record[r] = (int(p),int(n))
                if label=="Stripe":
                    assert a.endswith(f"eval% rankRows (quickRanks (frontPattern {p})) {n}⟩\n")
                    slim += len(f"def b{r} := cert {p} {n} (eval% makeRows {p} {n}) (by decide +kernel)\n".encode())
        tree = next(l for l in read(book).splitlines(True) if l.startswith("def "))
        leaves = re.findall(r"b("+label+r"\d+)",tree)
        assert sorted(leaves)==sorted(record)
        keys.append([record[x] for x in leaves])
        trees.append(re.sub(r"b"+label+r"\d+","leaf",tree.split("fun p => ")[1]))
        print(label,len(names),size,len(leaves),old,len(tree.encode()),slim)
    assert trees[0]==trees[1]
    assert len(set(p for p,n in keys[0]))==572
    assert [(p,n+4) for p,n in keys[0]]==keys[1]


if __name__=="__main__":
    main()
