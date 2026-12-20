"""Compare every power-of-two window with the archived tighter bound."""
from ast import literal_eval
from incomplete_path_discount_check import ROOT, certificate

data = (ROOT / "src/Uniform2754IncompletePhaseLossData.lean").read_text()
count = 0
for q in range(4, 29):
    known, _, _, span = certificate(q)
    rows = literal_eval(data.split(f"def TT{q} : List (List ℕ) :=")[1].split("]]")[0].strip()+"]]")
    for r in range(1, 46):
        for h in range(12):
            price = span(r, 2**h)
            assert price <= min(known[r], 2**h, rows[r-1][h]), (q, r, h)
            count += 1
print(count, "power-of-two windows checked")
