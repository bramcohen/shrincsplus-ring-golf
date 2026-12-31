"""Check a saturated price functional on direct grouped columns."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import DirectOpenRanks2752 as ranks

G = ranks.G


def capped(q, table, cutoff):
    den = G.sat.moments.DEN
    assert den % 2**74 == 0
    result = []
    for c, row in enumerate(table[:q+1]):
        values = [G.sat.up(x << 74, den << (8*i)) for i, x in enumerate(row[:q-c+1])]
        if cutoff < len(values):
            cap = max(values[cutoff:])
            values[cutoff:] = [cap]*(len(values)-cutoff)
        result.append([(a*(den >> 74)) << (8*i) for i,a in enumerate(values)])
    return result


def run(q, source, table, grouped, panels):
    base = G.contract(q,source[3],source[4],table,grouped,panels)
    for cutoff in [8,9,10]:
        t = capped(q,table,cutoff)
        n = G.contract(q,source[3],source[4],t,grouped,panels)
        assert n >= base
        print(q,cutoff,G.sat.up(n*10**6,G.X),G.sat.up((n-base)*10**9,G.X),hex(n),flush=True)


if __name__ == "__main__":
    q = 22
    source = G.sat.books()
    table = G.sat.terminal_inputs()
    panels = list(G.price_inputs(q))
    tags = ranks.broaden(q,source[2],0,0,7)
    grouped = G.grouped(q,G.early(q,(*source[:2],tags,*source[3:])))
    run(q,source,table,grouped,panels)
