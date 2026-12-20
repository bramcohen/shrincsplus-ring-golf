"""Check local residual windows against the archived sweep and cap recursion."""
from ast import literal_eval
from functools import cache
from incomplete_path_discount_check import ROOT, levels
from deep_shapes import gap, cap

data = (ROOT / "src/Uniform2754IncompletePhaseLossData.lean").read_text()
count = leaves = 0
for q in range(4, 29):
    rows = literal_eval(data.split(f"def T{q} : List (List ℕ) :=")[1].split("]]")[0].strip()+"]]")
    span = levels(q)

    @cache
    def tighter(r, w):
        if r == 45:
            return cap(q, r, w)
        ans = min(cap(q, r, w), rows[r-1][0])
        if 2*w <= 2049:
            ans = min(ans, (q+tighter(r+1, 2*w))//2)
        return ans

    for t in range(2, 29):
        for length in range(1, gap(q, t+11)+1):
            depth = min(35-t, 10-(length-1).bit_length())
            r = t+11+depth
            width = length << depth
            assert width <= 1024 and r <= 46
            if r < 46:
                assert span(r, width) <= tighter(r, width)
                count += 1
            else:
                leaves += 1
print(count, "residual windows and", leaves, "terminal cases checked")
