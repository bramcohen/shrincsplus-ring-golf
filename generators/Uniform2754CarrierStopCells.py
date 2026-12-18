"""Per-cell export of the stopped-carrier booking (Uniform2754ChainRepairPhysicalCarrierStop.csv).

Uniform2754ChainRepairPhysicalCarrier.py in mode `stop` runs Uniform2754ChainRepairPhysicalBulk.py
on its own scratch directory.  Bulk.py books each cell (u,q,t,m) as

    tk     = 1 + ceil(F(str(z)) * 2049/2048 * fees[u,q] * 1025 * 1024)      (Bulk.py:140)
    booked = min(ordered, tk)                                                (Bulk.py:141)

and then sums the cells of a load into one CSV row (`res[k[:2]].update(alt)`, Bulk.py:142-143).
This script executes the unmodified Bulk.py text with four textual patches, each asserted to occur
exactly once:

  1. 'pack_rank_terminal.bin' -> WORK/'rankterminal.bin'   (the same replacement Carrier.py makes)
  2. the exec of PhysicalPlain.py -> the same Plain/OrbitDirect text, patched only so that it
     (a) reads the stop-mode ordered files for the selected loads only and (b) tolerates the
     pack_high_narrow41..45.csv inputs that are not in the repository.  Those files only feed the
     `reference`/`plain`/`flat` alternatives, never `exactMax`; their absence is reported.
  3. `for q in range(29,74)` -> the selected loads
  4. after `alt[name]=min(ordered,tk)` a call to the cell hook, which records the cell before
     aggregation.  The hook never changes any value.

The two final asserts on res['total'] are dropped (the `plain` one is already dropped by
Carrier.py; the `reference` one depends on the missing narrow files).  With all 129 loads the
row CSV that Bulk.py itself writes is kept next to the cell CSV for a byte comparison.

Only the booked column `exactMax` is exported.  Per cell:

  u, q, t        width, population, Python first-failure (cut) date 1..26
  j              Lean cut index, j = t - 1  (HighSourceOrbitFloor.lean:46 `floor k i = 11-(4+k)-(i+1)`
                 against Bulk.py:120 `rawMarkers(max(0, 11 - log2 u - t))`)
  m, leanM       Python class 3..11, Lean `m : Fin 9` = min 8 (m-3)  (OrbitClasses.lean `classOf`)
  s, sKind       the census cut b (Bulk.py:114-117; the Lean offered start s of `PinDates`,
                 `datesFrom s = [s, s+4, .., 32]`, terminal at 36) of the single source whose
                 charge alone is least for this cell; sKind = b, or G for the guard-contact
                 fallback A[0]*(2q/2048) (Bulk.py:125), which has no rolling start.
  sAttains       1 if that single source alone gives exactly the booked z.  0 means Bulk.py's
                 entrywise minimum (Bulk.py:129) mixes sources within the cell.
  zBestSingle, tkBestSingle   charge and tick of that single source
  inPinRange     1 if 4 <= t <= 26 (the carrier_price_pin range; t = 1..3 is the separate row)
  atB            1 if s = j (Lean `AtB c : c.s = c.j`); never with s = b since b >= t + 10
  z              str(z) exactly as Bulk.py:140 rationalises it
  fee            fees[u,q] as the exact weight string of alias29_high_totals.csv
  ordered        plain/ordered cost, 10**50 where absent (t < 4, m > 8, or q > 53)
  tk, booked     as above; via = tk | ordered | tie

Run (from any directory; inputs are passed as paths):

    python3 -I Uniform2754CarrierStopCells.py SRC WORK OUT.csv [--loads 29-73] [--booked CSV]

SRC   trade2755 directory of a checkout of the commit below (Bulk.py, Plain.py, OrbitDirect.py,
      unified_small.py, pack_high_first.py and their inputs; the code reads sibling directories)
WORK  the stop-mode Bulk scratch directory: mark0..6.txt, rankterminal.bin, pad{tier}_{b}.bin and,
      for loads q <= 53, the stop-mode {plain,sym}{q}_{t}.txt (q<35) / {high,flat}{q}_{t}.txt files
"""
import argparse
import csv
import hashlib
import os
import sys
import time
from fractions import Fraction as F
from pathlib import Path

COMMIT = 'c9858c6e2262d70ace183854f874cb96ab066a30'   # origin/bramcohen/shrincs-golf
BULK = 'Uniform2754ChainRepairPhysicalBulk.py'
PLAIN = 'Uniform2754ChainRepairPhysicalPlain.py'
DIRECT = 'Uniform2754HighSourceOrbitDirect.py'
# git blob ids at COMMIT; the script refuses other versions
BLOBS = {
    BULK: '34d8e3e8a4115678e58cc2159d38b6f14bd81585',
    PLAIN: '99df219221fee826f8db3dd94970f61349263ce8',
    DIRECT: 'e91f51c67964de918f634f57caca36c4ec586048',
}
TOTAL = 513_889_167
NONE = 10**50
FIELDS = ['u', 'q', 't', 'j', 'm', 'leanM', 's', 'sKind', 'sAttains', 'inPinRange', 'atB',
          'z', 'fee', 'ordered', 'tk', 'booked', 'via', 'zBestSingle', 'tkBestSingle']


def blob(path):
    data = Path(path).read_bytes()
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def once(text, old, new):
    assert text.count(old) == 1, (old, text.count(old))
    return text.replace(old, new)


def loads(spec):
    lo, _, hi = spec.partition('-')
    return list(range(int(lo), int(hi or lo) + 1))


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument('src', type=Path)
    ap.add_argument('work', type=Path)
    ap.add_argument('out', type=Path)
    ap.add_argument('--loads', default='29-73')
    ap.add_argument('--booked', type=Path, help='CarrierStop.csv to check the row sums against')
    a = ap.parse_args()
    src, work, out = a.src.resolve(), a.work.resolve(), a.out.resolve()
    Q = loads(a.loads)
    full = Q == list(range(29, 74))
    start = time.time()

    os.chdir(src)
    sys.path.insert(0, str(src))
    for name, want in BLOBS.items():
        got = blob(name)
        assert got == want, (name, got, want)

    missing = [f'pack_high_narrow{q}.csv' for q in range(35, 46) if not Path(f'pack_high_narrow{q}.csv').exists()]
    direct = Path(DIRECT).read_text().split('def price(rule)')[0]
    direct = once(direct, " for row in csv.DictReader(open(name+'.csv')):",
                  " for row in (csv.DictReader(open(name+'.csv')) if __import__('os').path.exists(name+'.csv') else ()):")
    direct = once(direct, 'assert lo==853474933,lo', 'pass')
    plain = Path(PLAIN).read_text().split('tot=defaultdict')[0]
    plain = once(plain, "exec(Path('Uniform2754HighSourceOrbitDirect.py').read_text().split('def price(rule)')[0])",
                 'exec(__direct__)')
    plain = once(plain, 'for q in range(29,54):', 'for q in [x for x in __loads__ if x<54]:')

    bulk = Path(BULK).read_text()
    bulk = once(bulk, "'pack_rank_terminal.bin'", "__work__/'rankterminal.bin'")
    bulk = once(bulk, "exec(Path('Uniform2754ChainRepairPhysicalPlain.py').read_text().split('tot=defaultdict')[0],ns)",
                "ns['__direct__']=__direct__;ns['__loads__']=__loads__\nexec(__plain__,ns)")
    bulk = once(bulk, 'for q in range(29,74):', 'for q in __loads__:')
    bulk = once(bulk, '                    alt[name]=min(ordered,tk)\n',
                '                    alt[name]=min(ordered,tk)\n'
                '                    __cell__(u,q,t,m,name,z,ordered,tk,alt[name],arrays[name],V,mult)\n')
    bulk = once(bulk, "assert res['total']['reference']==853474933\n", '')
    bulk = once(bulk, "assert res['total']['plain']==891421404\n", '')

    import numpy as np
    cells = []

    def conv(p, mult, q):
        z = np.zeros(q + 3)
        for c in range(3):
            z[c:c + q + 1] += p[c] * mult / 1024**c
        return z

    def pick(row, m):
        return row[m] if m < 11 else 2 * sum(row[m:])

    def cell(u, q, t, m, name, z, ordered, tk, booked, A, V, mult):
        if name != 'exactMax':
            return
        # Recompute Bulk.py:125-131 source by source; the entrywise minimum must give z back.
        srcs = {'G': A[0, :, :q + 1, 0] * (2 * q / 2048)}
        p = srcs['G']
        for b, v in V.items():
            idx = min(10, max(0, t + 21 - b))
            ratio = 2049 / 1024 if b - t == 10 else 1
            srcs[b] = ratio * (A[idx, :, :q + 1, :q + 1] @ v)
            p = np.minimum(p, srcs[b])
        assert pick(conv(p, mult, q), m) == z
        single = {k: pick(conv(x, mult, q), m) for k, x in srcs.items()}
        best = min(single, key=lambda k: (single[k], 0 if k == 'G' else -k))
        fee = g['fees'][u, q]
        tkb = 1 + __import__('math').ceil(F(str(single[best])) * F(2049, 2048) * fee * 1025 * 1024)
        s = '' if best == 'G' else best
        j = t - 1
        cells.append(dict(
            u=u, q=q, t=t, j=j, m=m, leanM=min(8, m - 3), s=s, sKind='G' if best == 'G' else 'b',
            sAttains=int(single[best] == z), inPinRange=int(4 <= t <= 26), atB=int(s != '' and s == j),
            z=str(z), fee=weights[u, q], ordered=ordered, tk=tk, booked=booked,
            via='tie' if ordered == tk else 'tk' if tk < ordered else 'ordered',
            zBestSingle=str(single[best]), tkBestSingle=tkb))

    weights = {}
    with open('alias29_high_totals.csv') as f:
        for row in csv.DictReader(f):
            if row['role'] != 'endpoint':
                weights[int(row['width']), int(row['q'])] = row['weight']
    rows_out = out.with_name(out.stem + '.rows.csv')
    argv = ['script', str(src), str(work)] + (['--output', str(rows_out)] if full else [])
    if full and rows_out.exists():
        rows_out.unlink()
    sys.argv = argv
    g = dict(__name__='bulk', __work__=work, __plain__=plain, __direct__=direct, __loads__=Q, __cell__=cell)
    exec(compile(bulk, BULK, 'exec'), g)
    for k, w in weights.items():
        if k in g['fees']:
            assert F(w) == g['fees'][k]

    cells.sort(key=lambda c: (c['u'], c['q'], c['t'], c['m']))
    with out.open('w', newline='') as f:
        w = csv.DictWriter(f, FIELDS, lineterminator='\n')
        w.writeheader()
        w.writerows(cells)

    # ---- checks and summary ----
    from collections import defaultdict
    per = defaultdict(int)
    for c in cells:
        per[c['u'], c['q']] += c['booked']
    print('cells', len(cells), 'loads', len(per), 'missing inputs', missing or 'none')
    if a.booked:
        with a.booked.open() as f:
            ref = {(int(r['width']), int(r['q'])): int(r['exactMaxTicks']) for r in csv.DictReader(f)}
        bad = [(k, per[k], ref[k]) for k in sorted(per) if per[k] != ref[k]]
        print('rows checked', len(per), 'mismatching', len(bad))
        for k, got, want in bad:
            print('  MISMATCH', k, 'cells', got, 'booked', want, 'diff', got - want)
        print('sum over checked rows', sum(per.values()), 'booked', sum(ref[k] for k in per))
        if full:
            print('grand total', sum(per.values()), 'expected', TOTAL, sum(per.values()) == TOTAL)
    via = defaultdict(int)
    for c in cells:
        via[c['via']] += 1
    print('via', dict(via))
    print('atB', sum(c['atB'] for c in cells), 'G-best', sum(c['sKind'] == 'G' for c in cells),
          'mixed (sAttains=0)', sum(1 - c['sAttains'] for c in cells),
          'outside 4..26', sum(1 - c['inPinRange'] for c in cells))
    tkc = [c for c in cells if c['tk'] <= c['ordered']]
    best, bestpos, zero = None, None, 0
    for c in tkc:
        scale = F(2049, 2048) * F(c['fee']) * 1025 * 1024
        x = F(c['z']) * scale
        mg = (c['tk'] - 1) - x
        assert 0 <= mg < 1
        zero += x == 0
        if best is None or mg < best[0]:
            best = (mg, c, x)
        if x > 0 and (bestpos is None or mg < bestpos[0]):
            bestpos = (mg, c, x)
    print('tk-booked cells (tk <= ordered)', len(tkc), 'of which z = 0 (tk = 1, margin 0)', zero)
    for tag, b in (('all', best), ('z > 0', bestpos)):
        if b:
            mg, c, x = b
            print(f'smallest margin (tk-1)-z*scale [{tag}]', float(mg), 'exact', mg,
                  'at', {k: c[k] for k in ('u', 'q', 't', 'm', 'tk')},
                  'relative to z*scale', float(mg / x) if x else 'z=0')
    try:
        import resource
        print('peak RSS MiB', round(resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1024, 1))
    except ImportError:
        pass
    print('wall s', round(time.time() - start, 1))


if __name__ == '__main__':
    main()
