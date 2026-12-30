"""Write, or check, the Lean selection tables src/Uniform2752RetainedSelectionTab<c>.lean.

For each coverage c of the load-29 wave, the table lists, for every count
vector k of total at most four, the polynomial terms whose weight counts K
extend k, each as (ways(peak K, K, k) * num * 65536^(4-|K|), K).  This is
SelCheck.table (polynomial TK 29 c) of Uniform2752RetainedSelectionCheck; the
Lean modules prove that equality by decide +kernel.  The polynomial and ways
are the transliterations in RetainedSelection2752.py.

usage: RetainedSelectionTables2752.py [--write]   (run from the checkout root)
"""
import sys
from itertools import product

g = {'__name__': 'tables'}
exec(open('docs/reduction/scripts/RetainedSelection2752.py').read().split('if __name__')[0], g)
COVS = sorted(set(g['COVERAGE']))
NS = 'Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded.SelCheck'
COMPS = [k for k in product(range(5), repeat=8) if sum(k) <= 4]


def L(xs):
    return '[' + ','.join(str(x) for x in xs) + ']'


def module(c):
    T = g['polynomial'](29, c)
    vector, ways, peak = g['vector'], g['ways'], g['peak']
    rows = []
    for k in COMPS:
        ents = []
        for J, v in T:
            K = vector(J)
            if all(k[i] <= K[i] for i in range(8)):
                assert sum(K) <= 4
                ents.append(f'({ways(peak(K), K, k) * v * 65536 ** (4 - sum(K))},{L(K)})')
        rows.append(f'({L(k)},[' + ','.join(ents) + '])')
    P = 'Uniform2752InteriorBandTariff.polynomial TK 29'
    return '\n'.join([
        'import Uniform2752RetainedSelectionCheck',
        '',
        f'/-! The selection table at coverage {c}, written by',
        'docs/reduction/scripts/RetainedSelectionTables2752.py. -/',
        f'namespace {NS}',
        'open Uniform2752InteriorBandTariffCheck (TK)',
        'set_option maxRecDepth 100000',
        '',
        f'def tab{c} : List (List ℕ × List (ℕ × List ℕ)) := [\n' + ',\n'.join(rows) + ']',
        '',
        f'theorem small{c} : small ({P} {c}) = true := by decide +kernel',
        '',
        f'theorem table{c} : table ({P} {c}) = tab{c} := by decide +kernel',
        '',
        f'end {NS}',
        ''])


write = '--write' in sys.argv
same = 0
for c in COVS:
    path = f'src/Uniform2752RetainedSelectionTab{c}.lean'
    text = module(c)
    if write:
        open(path, 'w').write(text)
        same += 1
    else:
        try:
            same += open(path).read() == text
        except FileNotFoundError:
            pass
print(f'selection tables {len(COVS)} match {same}')
