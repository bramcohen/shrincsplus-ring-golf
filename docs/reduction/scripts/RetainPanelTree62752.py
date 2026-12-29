"""Build a binary dispatcher over the verified width-16 input slices."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainCards62752 import NS, sources, header, name


def code(key):
    return sum(x*16**i for i, x in enumerate(reversed(key)))


def tree(kind, items, indent=4):
    if len(items) == 1:
        label = name(kind, items[0])
        return f"(PriceCache.Cards.leaf {label} {label}_eq)"
    i = len(items)//2
    threshold = code(items[i])
    pattern = {
        "Front": "(d,m,r,b,_,_,_) => decide ((((d.val*16+m)*16+r)*16+b)",
        "Rear": "(r,l,v,_,a,_,_) => decide ((((r*16+l)*16+v)*16+a)",
        "Rank": "(s,p,y,j,_) => decide ((((s*16+p)*16+y)*16+j)",
    }[kind]
    sep = "\n" + " "*indent
    return (f"(PriceCache.Cards.branch (fun | {pattern} < {threshold}))" + sep +
            tree(kind, items[:i], indent+2) + sep + tree(kind, items[i:], indent+2) + ")")


def dispatch(kind):
    parts = [(mod, keys) for mod, k, keys in sources() if k == kind]
    rows = sorted(key for _, keys in parts for key in keys)
    assert len(set(map(code, rows))) == len(rows)
    return header([mod for mod, _ in parts]) + f"""noncomputable def all{kind} : PriceCache.Cards (PriceCache.read{kind} (tables 6)) :=
  {tree(kind, rows)}

end {NS}
"""


def combine():
    imports = [f"Retain{k}Tree62752" for k in ("Front", "Rear", "Rank")]
    return header(imports) + f"""theorem allInputs :
    PriceCache.Cards.cached allFront allRear allRank = tables 6 :=
  PriceCache.Cards.cached_eq _ _ _

end {NS}
"""


if __name__ == "__main__":
    print(dispatch(sys.argv[1]) if len(sys.argv) > 1 else combine(), end="")
