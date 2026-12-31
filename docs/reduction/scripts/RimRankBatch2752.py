"""Price the six residual packed rank files as checked blocks."""
from pathlib import Path
import re
import sys

sys.path.insert(0,str(Path(__file__).resolve().parent))
from RimRankShare2752 import read


def main():
    assert __debug__
    entries = {}
    for i in range(6):
        data = read("Packed"+str(i))
        for label,p,n in re.findall(r"def r(Stripe\d+) : Record := ⟨frontPattern (\d+), (\d+),",data):
            assert label not in entries and 0<=int(p)<4096 and 5<=int(n)<=8
            entries[label] = int(p)+4096*(int(n)-5)
    dispatch = read("StripeBook").split("fun p => ")[1].splitlines()[0]
    codes = [entries[s] for s in re.findall(r"b(Stripe\d+)",dispatch)]
    keys = [z%4096 for z in codes]
    assert len(keys)==572 and sorted(set(keys))==keys
    cuts = sorted(map(int,re.findall(r"p < (\d+)",dispatch)))
    assert cuts==keys[1:]
    for width in (4,8,16):
        text = ""
        for i in range(0,len(keys),width):
            names = ",".join(map(str,codes[i:i+width]))
            text += f"def d{i} := eval% rowsOf [{names}]\n"
            text += f"def c{i} := certify d{i} (by decide +kernel)\n"
            text += f"#print axioms c{i}\n"

        def tree(lo,hi):
            if hi-lo==1:
                return f"c{lo*width}"
            mid = (lo+hi)//2
            return f"(if p < {keys[mid*width]} then {tree(lo,mid)} else {tree(mid,hi)})"

        groups = (len(keys)+width-1)//width
        text += "def stripe : Book := fun p => select p "+tree(0,groups)+"\n"
        print(width,groups,len(text.encode()),43418+21135-12000-len(text.encode()))


if __name__=="__main__":
    main()
