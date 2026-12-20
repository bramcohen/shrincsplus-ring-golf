"""Recompute the sharper span prices and test the resulting path recurrence."""
from ast import literal_eval
from fractions import Fraction
from functools import cache
from incomplete_projection import ROOT, total


@cache
def certificate(q):
    rows = {}
    known = {45: 2*q, 46: q}
    previous = {45: 3*q}

    @cache
    def span(t, w):
        z = min(known[t], w)
        if t < 46 and w <= 1024:
            return min(z, (q+span(t+1, 2*w))//2)
        return z

    for t in range(44, 0, -1):
        def bounds(n, r):
            parts = []
            fees = 0
            for h in range(1, min(11, 45-t)+1):
                width = min(n, 2**h, ((n+q)*2**h+2048*r)//2049)
                parts.append(width)
                fees = 2*fees+width
                e = known[t+h]
                yield (q*fees+e*width)//2**h, h, 0
                if h == 11:
                    caps = [span(t+h, 2**(10-j)) for j in range(11)]
                    for m in [width]+[q*x for x in parts if q*x < width]:
                        extra = sum(max(0, m-q*x)*c for x, c in zip(parts, caps))
                        yield (q*fees+2*m+e*(width-m)+extra)//2048, h, m

        def possible(n, r):
            return all(n <= limit for limit, _, _ in bounds(n, r))

        def scan(top, stop, penalty):
            intervals = []
            while top > stop:
                low = stop+1
                while True:
                    r = min(2049-low, max(0, top+q-penalty))
                    bound, h, m = min(bounds(top, r))
                    if bound < low:
                        intervals.append((low, h, m))
                        top = low-1
                        break
                    low = bound+1
                    assert low <= top
            return intervals

        best = q
        known[t] = 0
        for n in range(min(2049, total(q, t), previous[t+1]), 0, -1):
            if n+q <= best:
                break
            upper = min(2049-n, n+q)
            if not possible(n, upper):
                continue
            known[t] = max(known[t], n)
            lower = -1
            while upper > lower+1:
                middle = (upper+lower)//2
                if possible(n, middle):
                    upper = middle
                else:
                    lower = middle
            best = max(best, n+q-upper)
        previous[t] = best
        rows[t] = (scan(min(2049, total(q, t), previous[t+1]), known[t], 0),
                   scan(known[t], best-q, best+1))
    return known, previous, rows, span


def levels(q):
    return certificate(q)[-1]


def stored(name):
    data = (ROOT / "src/Uniform2754IncompletePathData.lean").read_text()
    pairs = literal_eval(data.split("def "+name+" : List Qp :=")[1].split("]")[0].strip()+"]")
    return [Fraction(a, b) for a, b in pairs]


def check():
    send = stored("SD")
    count = 0
    for q in range(4, 29):
        span = levels(q)
        price = stored("PL"+str(q))
        new = {}
        for t in reversed(range(1, 45)):
            w = 2**(46-t)
            base = Fraction(6814, 13005)*q*((w+2048)//2049)/w
            choices = [(q*send[t+h-1]+span(t+h, 2**h))*new[t+h]/2**h
                       for h in range(1, min(11, 44-t)+1) if (t+h-1)//4 != (t-1)//4]
            new[t] = min([base]+choices)
            assert new[t] <= price[t-1], (q, t, float(new[t]/price[t-1]))
            count += 1
    print(count, "path prices covered by the revised span calculation")


if __name__ == "__main__":
    check()
