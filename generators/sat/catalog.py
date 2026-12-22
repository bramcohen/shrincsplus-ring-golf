"""Index terminal offers by row key. Lean checks every stored value."""
from collections import defaultdict
from pathlib import Path
import csv

from emit import literal, struct
from index import index
from layout import Key, pack


def prices(folder, n):
    suffix = "Rounded" if n < 9 else "Joint"
    path = Path(folder)/f"Uniform2754ChainOrderedProofNativeQ{n}{suffix}.csv"
    rows = {b:defaultdict(dict) for b in (8,9,10)}
    with path.open(newline="") as stream:
        for raw in csv.DictReader(stream):
            q,b,i,k,x,y,z,t,c,v = (int(raw[a]) for a in "q b i k x y z tag c numerator".split())
            if q != n or raw["kind"] not in ("kept","other") or not 0 <= c < 4:
                raise ValueError("invalid terminal record")
            key = Key(int(raw["kind"]=="other"),i,k,x,y,z,t).code()
            if c in rows[b][key]:
                raise ValueError("duplicate terminal price")
            rows[b][key][c] = v
    for group in rows.values():
        if not group or any(len(row) != 4 for row in group.values()):
            raise ValueError("missing terminal price")
    return rows


def tables(group,n,block):
    keys = sorted(group)
    amounts = [sum(group[key].values()) for key in keys]
    bits = max(v.bit_length() for v in amounts)
    a,b,buckets,size,delta,positions = index({k:j for j,k in enumerate(keys)})
    body = struct("locator","Atlas",dict(groups=0,offsets=0,keys=0,mulA=a,mulB=b,
                  buckets=buckets,size=size,delta=delta,positions=positions,poolSize=0))
    body += f"""def entries : Billing.Catalog where
  locate := locator.position
  size := {len(keys)}
  keys := {literal(pack(keys,32))}
  bits := {bits}
  amounts := {literal(pack(amounts,bits))}

"""
    for c in range(4):
        if c == 3:
            path = f"Memo.Portable.Q{n}P{4*block+c}"
            fine = f"(Memo.concat {path}.F)"
            pool = f"(Memo.concat {path}.{'Gp' if n < 9 else 'M'})"
        else:
            path = f"Memo.FramesQ{n}T{4*block+c+1}BP"
            fine, pool = f"{path}.kept", f"{path}.other"
        word = pack((group[key][c] for key in keys),bits)
        body += f"""def v{c} : ℕ := {literal(word)}
theorem col{c} : entries.column {fine} {pool} v{c} = true := by decide +kernel

"""
    body += f"""def values (c : Fin 4) := match c.val with
  | 0 => v0
  | 1 => v1
  | 2 => v2
  | _ => v3

theorem valid : ∀ j < entries.size, entries.validAt
    (Billing.combine fun c => Sparse.Index.Final{n}.terminals (stamp {block} c)) j := by
  apply Billing.Catalog.four (v := values)
  · intro c
    fin_cases c
    · exact Billing.Catalog.column_eq col0
    · exact Billing.Catalog.column_eq col1
    · exact Billing.Catalog.column_eq col2
    · exact Billing.Catalog.column_eq col3
  decide +kernel

#print axioms valid
"""
    return body
