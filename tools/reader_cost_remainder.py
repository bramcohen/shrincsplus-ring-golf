"""Read-only measurements for ReaderCostRemainder2752."""
from collections import Counter, defaultdict
import csv
from decimal import Decimal
from pathlib import Path
import re
import runpy
import sys

src = Path(__file__).resolve().parents[1] / 'src'
audit = runpy.run_path(str(src.parent / 'tools/reader_cost_audit.py'))


def family(m):
    s = re.sub(r'^(Uniform275[24]|Alias29)', '', m)
    if re.match(r'Uniform2754Load\d', m):
        return 'Load'
    for p in ('FinalPProductCell', 'PairedLowRun', 'PairedHigh', 'RimArithmeticFusion',
              'RimArithmetic', 'ChainRim', 'ChainCompact', 'FinalPProduct', 'PairedLow',
              'Integer', 'ChainRadius', 'ChainLate', 'ChainDetailed', 'Chain'):
        if s.startswith(p):
            return p
    return 'other'


def inventory(mods):
    groups = defaultdict(list)
    size = Counter()
    for m, row in mods.items():
        g = family(m)
        groups[g].append(row)
        size[g] += int(row['bytes'])
        if match := re.search(r'Cell\d+_\d+(Step[A-G])', m):
            groups[match[1]].append(row)
        if g == 'Load':
            groups['Load'+re.sub(r'\d', '', m.split('Load')[1])+'*'].append(row)
    assert sum(size.values()) == 542586301
    size['PairedLow'] -= 43118541
    size['RimArithmeticFusion'] -= 312367751 + 5674114
    groups['all'] = list(mods.values())
    size['all'] = sum(size.values())
    for g in sorted(groups):
        times = [Decimal(r['best_s']) for r in groups[g] if r['best_s']]
        print(g, size.get(g,'-'), len(groups[g]), len(times), sum(times))


def compact(mods, base):
    for field, width, n in [('protos', 1029, 64), ('tags', 53, 512)]:
        values = set()
        count = 0
        size = 0
        for m, row in mods.items():
            if row['kind'] != 'excluded' or 'ChainCompactStore' not in m:
                continue
            data = (base / (m+'.lean')).read_bytes()
            size += len(data)
            assert len(data) == int(row['bytes'])
            line = next(x for x in data.decode().splitlines() if x.startswith('def '+field))
            assert f'fieldAt {width} ' in line and line.endswith(f'(i%{n})')
            chunks = re.findall('0x[0-9a-fA-F]+', line)
            assert len(chunks) == 1 + line.count('then ')
            for literal in chunks:
                v = int(literal, 16)
                for _ in range(n):
                    v, word = divmod(v, 1 << width)
                    values.add(word)
                    count += 1
                assert v == 0
        bits = (len(values)-1).bit_length()
        print(field, size, count, len(values), bits, count*width, count*bits+len(values)*width)


def tables(mods, base):
    masks = Counter()
    totals = Counter()
    pairs = Counter()
    for m, row in mods.items():
        g = family(m)
        if row['kind'] != 'excluded' or g not in ('PairedLowRun', 'PairedHigh', 'RimArithmetic'):
            continue
        data = (base / (m+'.lean')).read_bytes()
        assert len(data) == int(row['bytes'])
        if g == 'PairedLowRun':
            block = data[data.index(b'def offers'):data.index(b'def source')]
            mask = 0
            entries = re.findall(rb'\| (\d+),(\d+),(\d+) => (0x\w+)', block)
            for x,y,z,w in entries:
                col = int(w, 16)
                assert col < 2**(208*18) and max(map(int,(x,y,z))) < 9
                for k in range(6):
                    bits = [bool((col >> (208*(3*k+f))) % 2**208) for f in range(3)]
                    assert all(bits) or not any(bits)
                    mask |= int(bits[0]) << (((9*int(x)+int(y))*9+int(z))*6+k)
                totals['columns'] += 1
            assert block.count(b'=>') == len(entries)+2
            masks[mask] += 1
            totals['retained'] += mask.bit_count()
            q = re.search(r'Run(\d+)B', m)[1]
            repl = (f'def sheet := generate {q} {hex(mask)} raw\n'
                    'def offers : Columns := sheet.1\ndef enormous := sheet.2\n')
            totals['run'] += len(block) - len(repl.encode())
        elif g == 'PairedHigh' and m.endswith('Data'):
            block = data[data.index(b'def localWords'):data.index(b'def output')]
            repl = ('def sheet := buildFast u b q D next\n'
                    'def localWords (i : Nat) := sheet.1[i]?.getD 0\n'
                    'def tailWords (i : Nat) := sheet.2.1[i]?.getD 0\n'
                    'def wideWord := sheet.2.2\n')
            totals['high'] += len(block) - len(repl.encode())
            totals['sheets'] += 1
        elif g == 'PairedHigh':
            continue
        elif m.endswith('EndExact78'):
            exps = iter(78-c-h for c in range(79) for h in range(79-c))
            for lit in re.findall(rb'0x[0-9a-fA-F]+', data):
                e = next(exps)
                d = 1020*32400**2
                v, rem = divmod(int(lit,16), d**e)
                assert rem == 0
                totals['ledger'] += max(0,len(lit)-len(f'({hex(v)} * {d}^{e})'))
            assert next(exps,None) is None
        else:
            pat = rb'^def (\w+) : [^\n=]+:= (\(0x[^\n]+\))\ntheorem \1_eq : \1 = (.+?) := by decide \+kernel$'
            for _, old, rhs in re.findall(pat,data,re.M):
                pairs[m] += len(old)-len(rhs)
                totals['pairs'] += 1
    print('masks', sum(masks.values()), len(masks), 'pair RHS',sum(pairs.values()),len(pairs))
    print(totals)
    print('residue',181425895-sum(pairs.values())-sum(totals[g] for g in ('run','high','ledger')))


def product(mods):
    meta, leaves = [], []
    for m in mods:
        if family(m) != 'FinalPProductCell':
            continue
        path = src/(m+'.lean')
        if not path.exists():
            continue
        text = path.read_text()
        meta.extend(re.findall(r'checkRange 0 6006 \(checkContractMeta (\d+) (\d+) 9 (\d+) stateBankCell sharedEBank\)',text))
        leaves.extend(re.findall(r'contractLeaf (\d+) (\d+) 9 (\d+) (\d+) stateBankCell sharedEBank panelOnes panelMask',text))
    assert sorted(meta) == sorted((q,u,j) for q,u,mask,j in leaves)
    assert min(int(q) for q,u,j in meta) >= 9
    def active(j,k,x,y,m,w,r):
        if m > 4 or k+m > 8 or (not m and r):
            return False
        if j == 0:
            return k and not (x+y+m+w+r)
        if j == 1:
            return not (w+r)
        if j == 2:
            return r != 1
        return j == 10 or not w or k+x+y+m+w == 9
    counts = [sum(bool(active(j,*s,r)) for s in audit['states']() for r in range(3))
              for j in range(11)]
    cells = Counter((q,u,mask) for q,u,mask,j in leaves)
    assert all({j for a,b,c,j in leaves if (a,b,c)==cell} == set(map(str,range(11)))
               for cell in cells)
    print('meta', len(meta),len(meta)*6006,7*6006,Counter(cells.values()),Counter(m for _,_,m in cells))
    print('cores',counts,sum(counts)*len(cells))
    print('dense',sum(2**(15 if j=='3' else 13) for q,u,mask,j in leaves),
          'active',sum(counts[int(j)]*(int(mask).bit_count() if j=='3' else 1) for q,u,mask,j in leaves))
    print('step comparisons',sum(audit['supported'](int(j),s) for q,u,j in meta for s in audit['states']())*48)


def load():
    before = after = 0
    for j in range(1,11):
        seen = set()
        for k,x,y,z,tx,ty,tz in audit['keys'](j):
            for c in range(7):
                for a in range(1 if j==1 else 7-c):
                    t = k+a+c
                    if t+x+y < 11:
                        before += t+1
                        seen.add((k,x,y,tx,ty,a,c))
        after += sum(k+a+c+1 for k,x,y,tx,ty,a,c in seen)
    print('edge requests, distinct prefixes',6*before,6*after)


if __name__ == '__main__':
    with open(sys.argv[1],encoding='utf-8') as f:
        modules = {r['module']:r for r in csv.DictReader(f,delimiter='\t')}
    inventory(modules)
    product(modules)
    load()
    compact(modules, Path(sys.argv[2]))
    tables(modules, Path(sys.argv[2]))
