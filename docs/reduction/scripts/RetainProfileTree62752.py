"""Choose the verified terminal profile for each load-six selector."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainJoinGroups62752 import NS, header, tag, group_keys, requests


def dispatch(rows, indent=4):
    if len(rows) == 1:
        return rows[0][1]
    mid = len(rows)//2
    point = rows[mid][0]
    sep = "\n" + " "*indent
    return (f"(choose (fun a => decide (selectorIndex a < {point}))" +
            sep + dispatch(rows[:mid], indent+2) + sep +
            dispatch(rows[mid:], indent+2) + ")")


def emit():
    keys = group_keys()
    modules = ["RetainFallback2752", "RetainFirstGroup62752", "RetainGroup00162752"]
    modules += [f"RetainGroup{tag(k)}62752" for k in keys]
    triples = sorted({k[:3] for k in requests()[1]})
    modules += [f"RetainSelected{tag(t)}62752" for t in triples]
    s = header(modules)
    s += """def selectorIndex : ColdJoin.Args → Nat
  | (k,e,l,i,f,_,_) => ((k*7+e)*7+l)*3+(if f then 2 else i.toNat)

"""
    names = {k: "group"+tag(k) for k in keys}
    names[0, 0, 0, 0] = "ColdJoin.First.firstGroup"
    names[0, 0, 1, 0] = "group001"
    rows = []
    for k, e, late in triples:
        triple = (k, e, late)
        prefix = tag(triple)
        fallback = "fallback"+prefix
        if any((*triple, off) not in names for off in range(3)):
            s += f"""noncomputable def {fallback} : Profile 16 priced6 :=
  fromCatalog (Selection.put (Selection.empty 16 6) {k} {e} {late} _ _ _
    Selection.selected{prefix}_0_eq Selection.selected{prefix}_1_eq
    Selection.selected{prefix}_2_eq) priced6

"""
        for off in range(3):
            index = ((k*7+e)*7+late)*3+off
            rows.append((index, names.get((*triple, off), fallback)))
    s += f"""noncomputable def complete : Profile 16 priced6 :=
  {dispatch(rows)}

end {NS}
"""
    return s


if __name__ == "__main__":
    print(emit(), end="")
