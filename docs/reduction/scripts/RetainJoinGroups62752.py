"""Generate verified profiles from the per-panel rates at width sixteen."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from RetainCards62752 import header, NS, requests, literal
from RetainQuotes62752 import order, panel_name, pack_indices, pack_name
from RetainColdJoin62752 import joined

FLAGS = ("false false", "true false", "false true")


def group_keys():
    return sorted(k for k, v in requests()[1].items() if v and sum(k[:3]) > 0
                  and k != (0, 0, 1, 0))


def rate_tree(indices, indent=4):
    if len(indices) == 1:
        return panel_name(indices[0])
    mid = len(indices)//2
    d, m, r, b = order()[indices[mid]]
    threshold = (d*16+m)*4+r
    sep = "\n" + indent*" "
    return (f"(Rates.branch (fun d m r _ => decide ((d.val*16+m)*4+r < {threshold}))" +
            sep + rate_tree(indices[:mid], indent+2) +
            sep + rate_tree(indices[mid:], indent+2) + ")")


def tag(key):
    return "".join(map(str, key))


def profiles(key):
    groups, by_selector, _, _ = requests()
    assert key in group_keys()
    k, e, late, off = key
    flags = FLAGS[off]
    prefix = tag(key)
    wanted = {t[:4] for t in by_selector[key]}
    indices = [i for i, t in enumerate(order()) if t in wanted]
    assert len(wanted) == len(indices)
    modules = [f"RetainSelected{prefix[:3]}62752", "RetainSample00162752"]
    modules.extend(pack_name(n) for n, group in enumerate(pack_indices())
                   if set(group).intersection(indices))
    pairs = [g[4:] for g in groups if g[:4] == key]
    s = header(modules) + f"""open RetainBatch2752

noncomputable def fees{prefix} : Rates priced6 :=
  {rate_tree(indices)}

"""
    for x, tx in pairs:
        with redirect_stdout(StringIO()):
            rows = joined(*key, x, tx)
        data = ",\n".join(f"  ({literal(a)},{w})" for a, w in
                           sorted(rows.items(), key=lambda p: tuple(reversed(p[0]))))
        label = f"profile{prefix}_{x}{tx}"
        arg = literal((k, e, late, off == 1, off == 2, x, tx))
        s += f"""def {label} : Batch ColdJoin.Key := [
{data}
]

theorem {label}_eq :
    charges 16 priced6 {arg} = {label} := by
  refine Rates.quoted fees{prefix} 16 {k} {e} {late} {flags} {x} {tx} _ _
    Selection.selected{prefix[:3]}_{off}_eq ?_
  decide +kernel

"""
    s += f"""noncomputable def group{prefix} : Profile 16 priced6 :=
  let b := empty 16 priced6
"""
    for x, tx in pairs:
        s += f"  let b := put b _ _ profile{prefix}_{x}{tx}_eq\n"
    return s + f"  b\n\nend {NS}\n"


if __name__ == "__main__":
    if len(sys.argv) == 1:
        for key in group_keys():
            print(f"RetainGroup{tag(key)}62752", len(requests()[1][key]))
    else:
        print(profiles(tuple(map(int, sys.argv[1]))), end="")
