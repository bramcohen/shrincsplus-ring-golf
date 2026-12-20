"""Check the revised windows at every fresh hop and load."""
from ast import literal_eval
from incomplete_path_discount_check import ROOT, levels

data = (ROOT / "src/Uniform2754IncompletePhaseLossData.lean").read_text()
count = 0
for q in range(4, 29):
    span = levels(q)
    rows = literal_eval(data.split(f"def TT{q} : List (List ℕ) :=")[1].split("]]")[0].strip()+"]]")
    for t in range(1, 45):
        for r in range(t+1, min(44, t+11)+1):
            if (t-1)//4 < (r-1)//4:
                assert span(r, 2**(r-t)) <= rows[r-1][r-t], (q, t, r)
                count += 1
print(count, "fresh windows checked")
