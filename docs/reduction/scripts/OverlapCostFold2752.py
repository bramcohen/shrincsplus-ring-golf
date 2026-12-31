"""Reconstruct active overlap costs from the checked payment inequalities."""
import re
import subprocess


def main():
    assert __debug__
    src = subprocess.check_output(["git","show",
        "315d20a4c:src/Uniform2754OutsideStoredOverlapUnits.lean"]).decode()
    scale = 1<<48
    word = int(src.split("reusedWord0 : Nat := ")[1].splitlines()[0],16)

    def val(s):
        if s=="reusedWord0":
            return word
        if not s.startswith("("):
            return int(s,0)
        n,code = re.search(r"read 49 (\d+) (0x[\da-f]+)",s).groups()
        z = int(code,16)
        total = last = 0
        for i in range(int(n)):
            tag,z = z%4,z>>2
            if tag==3:
                last,z = z%(1<<49),z>>49
            else:
                last = (0,scale,last)[tag]
            total += last << (49*i)
        assert z==0
        return total

    def table(name):
        part = src.split("def "+name+" :")[1].split("  | _ =>")[0]
        return {int(b):val(s) for b,s in re.findall(r"^  \| (\d+) => (.+)$",part,re.M)}

    ix,rep,n,old = map(table,["indexRow","reprRow","nReps","costRow"])
    tokens = [((2*x-1) << (9-i), (((2*x+1) << (9-i))+15)//16)
              for i in range(10) for x in range(2**i+1)]
    new = {}

    def fee(m,b,p):
        if b+3*m>=62:
            return scale
        return new[b,(ix[b]>>(3*p))%8,m]

    terms = 0
    for b in reversed(range(62)):
        row = [(l,j) for l,j in tokens if l<16*b+37 and b<j]
        for i in range(n[b]):
            p = (rep[b]>>(6*i))%64
            jumps = [j for l,j in row if p==0 or l>=16*(p-1)+37]
            for m in range((64-b)//3):
                terms += len(jumps)
                pay = (26*sum(fee(m,j,b+1) for j in jumps)+2046)//2047
                step = [fee(m-d,b+3*d,p) for d in (1,2,4,6,12) if d<=m]
                x = min(scale,max([pay]+step))
                y = (old[b]>>(49*(21*i+m)))%(1<<49)
                assert x==y,(b,i,m,p,x,y)
                new[b,i,m] = x
        packed = sum(new.get((b,i,m),scale) << (49*(21*i+m))
                     for i in range(n[b]) for m in range(21))
        assert packed==old[b]
    assert len(old)==62
    print(len(new),terms,len(src.split("def costRow")[1].split("def nReps")[0].encode()))


if __name__=="__main__":
    main()
