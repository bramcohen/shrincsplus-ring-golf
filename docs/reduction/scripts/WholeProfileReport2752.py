"""Read Lean 4.33.1 cumulative profiler categories from individual queue jobs."""
from decimal import Decimal as D
from pathlib import Path
from contextlib import redirect_stdout
import argparse
import re
import runpy
import sys

pilot = runpy.run_path(str(Path(__file__).with_name('WholePilotReport2752.py')))
HASH = {
    'B003': 'cb05f119fa7c38d81a15d517854cadf371d036055314bf2ea6976bd77d945733',
    'B032': 'f2360e3f6a5d29be4ce2d43f7cf87bd7a2853fb06537c38cc764b5977a2cce13',
    'B009': '35b0962435f8f2853868efeefbfca39a3c7ff5e3b1b70c03e44da4185dc27c74',
}
ROW = re.compile(r'[ \t]+(.+?)\s+(\d+(?:\.\d+)?(?:[eE][+-]?\d+)?)(ms|s)\s*')

def categories(text):
    lines = text.splitlines()
    starts = [i for i,line in enumerate(lines) if line.strip() == 'cumulative profiling times:']
    if len(starts) != 1:
        raise ValueError('expected one cumulative profiler footer')
    totals = {}
    for line in lines[starts[0]+1:]:
        match = ROW.fullmatch(line)
        if not match:
            if line.startswith('\t') and line.strip().startswith(('type checking','elaboration')):
                raise ValueError('bad profiler row')
            break
        label, value, unit = match.groups()
        if label in totals:
            raise ValueError('duplicate category '+label)
        totals[label] = D(value) / (1000 if unit == 'ms' else 1)
    if not {'type checking','elaboration'} <= totals.keys():
        raise ValueError('incomplete profiler footer')
    return totals

def ratio(x,y):
    return f'{x/y:.6f}' if y else 'NA'

def record(name,cat,wall=None,body=None):
    k,e = cat['type checking'],cat['elaboration']
    other = sum(cat.values())-k-e
    return [name,k,e,other,ratio(k,k+e),wall if wall is not None else 'NA',
            body if body is not None else 'NA',ratio(k,body)]

def self_test():
    sample = ('type checking of test took 15s\ncumulative profiling times:\n'
              '\tblocked 1.2e-05ms\n\telaboration 250ms\n\ttype checking 1s\n'
              '  3.10 real 1.09 user 1.01 sys\n')
    c = categories(sample)
    assert record('x',c)[1:5] == [D(1),D('.25'),D('1.2e-8'),'0.800000']
    assert record('x',c,D(3),D(2))[-1] == '0.500000'
    for bad in ('',sample*2,sample.replace('1s','1min'),sample.replace('elaboration','other'),
                sample.replace('blocked','elaboration')):
        try:
            categories(bad)
        except ValueError:
            continue
        raise AssertionError('accepted bad footer')
    print('self-test passed')

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--self-test',action='store_true')
    ap.add_argument('--logs',action='store_true',help='diagnostic only, no job validation')
    ap.add_argument('paths',type=Path,nargs='*')
    args = ap.parse_args()
    if args.self_test:
        if not __debug__:
            ap.error('enable assertions')
        return self_test()
    rows = []
    if args.logs:
        if not args.paths:
            ap.error('supply log files')
        print('UNVALIDATED FOOTERS',file=sys.stderr)
        for path in args.paths:
            rows.append(record(path.stem,categories(path.read_text())))
    else:
        if len(args.paths)!=3:
            ap.error('expected job directories B003 B032 B009')
        for path,(tag,n,_) in zip(args.paths,pilot['PLAN'],strict=True):
            with redirect_stdout(sys.stderr):
                wall,user,system,_ = pilot['measure'](path,(tag,n,HASH[tag]))
            cat = categories((path/('WholePilot'+tag+'.log')).read_text())
            rows.append(record(tag,cat,wall,pilot['clipped'](user,system)))
    print('module','K_s','E_s','other_profiled_s','K_over_KE','wall_s','body_cpu_s','K_over_body',sep='\t')
    for row in rows:
        print(*row,sep='\t')

if __name__ == '__main__':
    main()
