"""Replay each descending interval against its most permissive exit count."""
from incomplete_path_discount_check import certificate, total

count = 0
for q in range(4, 29):
    known, prior, rows, span = certificate(q)
    for t, (first, second) in rows.items():
        for top, stop, d, steps in (
            (min(2049, total(q, t), prior[t+1]), known[t], 0, first),
            (known[t], prior[t]-q, prior[t]+1, second),
        ):
            for low, h, m in steps:
                r = min(2049-low, max(0, top+q-d))
                widths = [min(top, 2**j, (2**j*(top+q)+2048*r)//2049)
                          for j in range(1, h+1)]
                w = widths[-1]
                assert 0 < low <= top and m <= w
                extra = sum(max(0, m-q*x)*span(t+h, 2**(h-i))
                            for i, x in enumerate(widths, 1))
                fee = sum(x*2**(h-i) for i, x in enumerate(widths, 1))
                assert q*fee+extra+2*m+known[t+h]*(w-m) < low*2**h
                top = low-1
                count += 1
            assert top <= stop
print(count, "interval inequalities verified")
