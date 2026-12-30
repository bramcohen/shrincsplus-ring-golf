"""Measure reversible profile encodings and substitutions in a ranked inventory."""
from pathlib import Path
import csv
import hashlib
from decimal import Decimal
from math import gcd
import re
import sys
import subprocess


def natural(text):
    """Read only natural literals and the binary concatenation tree."""
    tokens = iter(re.findall(r'catHex|0x[0-9a-fA-F]+|[0-9]+', text))

    def parse():
        token = next(tokens)
        if token != 'catHex':
            return int(token, 0)
        shift = int(next(tokens))
        return (parse() << shift) + parse()

    answer = parse()
    assert next(tokens, None) is None
    return answer


def emit(dest, name, text):
    path = dest / name
    data = text.encode()
    with path.open('xb') as out:
        out.write(data)
    print(hashlib.sha256(data).hexdigest(), name, len(data))


def profiles(root, dest=None):
    for f in sorted(root.glob('Uniform2754PairedLowProfile*B[79].lean')):
        src = f.read_text()
        lines = []
        high = src.split('def high : Table :=')[1].split('\ndef ', 1)[0]
        rows = re.findall(r'^  \| (\d+),(\d+),(true|false) => \((\d+),(.+)\)$', high, re.M)
        assert len(rows) == high.count('=> (') - 1
        size = len(" fun k d i =>\n  match k,d,i with\n  | _,_,_ => (0,0)")
        pairs = nonzero = 0
        for k, d, tag, cap, tree in rows:
            t = int(k) + int(d)
            s = 365 + 20*t
            n = (t+1)*6
            p = natural(tree)
            fields = [(p >> (s*i)) % (1 << s) for i in range(n)]
            assert p < 1 << (s*n) and sum(fields) == int(cap)
            assert fields[::2] == fields[1::2]
            vals = fields[::2]
            g = gcd(*vals) or 1
            quot = [v//g for v in vals]
            mask = sum(1 << i for i, v in enumerate(vals) if v)
            width = max(1, max(quot).bit_length())
            z = sum(v << (i*width) for i, v in enumerate(filter(bool, quot)))
            copy = z
            out = 0
            for i in range(n//2):
                if mask >> i & 1:
                    out += (copy % (1 << width))*g*(1+(1 << s)) << (2*i*s)
                    copy >>= width
            assert out == p and not copy
            pairs += len(vals)
            nonzero += mask.bit_count()
            line = f'  | {k},{d},{tag} => restore {s} {n//2} {hex(g)} {width} {hex(mask)} {hex(z)}\n'
            size += len(line)
            lines.append(line)
        if dest is not None:
            assert len(lines) == (132 if '28B' in f.stem else 90)
            prefix = src.split('def low : Table :=')[0]
            b = f.stem[-1]
            module = 'import ShrinkProfile2752\n' + prefix + 'open ShrinkProfile2752\n'
            for label, flag in [('low', 'false'), ('wide', 'true')]:
                args = f'registered 16 {b} k d {flag} i'
                module += f'def {label} : Table := fun k d i => (capital {args}, slab {args})\n'
            module += 'def high : Table := fun k d i =>\n  match k,d,i with\n'
            module += ''.join(lines) + '  | _,_,_ => (0,0)\n'
            module += src[src.index('def data : Data :='):]
            emit(dest, f.name, module)
            continue
        exact = 0
        for label, flag in [('low', 'false'), ('wide', 'true')]:
            body = src.split(f'def {label} : Table :=')[1].split('\ndef ', 1)[0]
            args = f'registered 16 {f.stem[-1]} k d {flag} i'
            exact += len(body) - len(f' fun k d i => (capital {args}, slab {args})')
        print(f.stem, len(rows), pairs, nonzero, len(high), size, len(high) - size, exact)


def delta_word(x, group):
    a = [(x >> (21*j)) % (1 << 21) for j in range(49)]
    assert a[0] in (0, 1 << 20)
    delta = [u-v for u, v in zip(a, a[1:])]
    assert min(delta) >= 0
    word, shift = a[0] >> 20, 1
    for start in range(0, 48, group):
        block = delta[start:start+group]
        w = max(block).bit_length()
        word |= w << shift
        shift += 5
        for d in block:
            word |= d << shift
            shift += w
    return word, shift


def restore(word, group):
    v = (word & 1) << 20
    out = v
    word >>= 1
    for j in range(1, 49):
        if (j-1) % group == 0:
            w = word % 32
            word >>= 5
        v -= word % (1 << w)
        word >>= w
        assert v >= 0
        out |= v << (21*j)
    return out


def compact(src, group, words=None):
    line = src.split('def protos')[1].splitlines()[0]
    assert '(i%64)' in line
    saved = 0
    for token in re.findall('0x[0-9a-f]+', line):
        chunk = int(token, 16)
        assert chunk < 1 << (1029*64)
        offsets = packed = pos = 0
        for i in range(64):
            row = (chunk >> (1029*i)) % (1 << 1029)
            word, bits = delta_word(row, group)
            assert pos < 1 << 16
            offsets |= pos << (16*i)
            packed |= word << pos
            pos += bits
        for i in range(64):
            tail = packed >> ((offsets >> (16*i)) % 65536)
            assert restore(tail, group) == (chunk >> (1029*i)) % (1 << 1029)
        expr = f'(restore {group} {hex(offsets)} {hex(packed)} (i%64))'
        if words is not None:
            words.append(expr)
        saved += len(token) - len(expr)
    return saved


def stores(root, dest):
    for depth in (3, 4, 9):
        base = f'Uniform2754ChainCompactStore{depth}'
        src = (root / (base+'.lean')).read_text()
        group = max((4, 6), key=lambda n: compact(src, n))
        words = []
        compact(src, group, words)
        raw = src.split('def protos (i : ℕ) := fieldAt 1029 ')[1].splitlines()[0]
        tree = raw.removesuffix(' (i%64)')
        assert tree != raw
        it = iter(words)
        new = re.sub('0x[0-9a-f]+', lambda m: next(it), tree)
        assert next(it, None) is None
        ns = f'Uniform2754.ChainCompact.Page.Dataset.ClosedB{depth}'
        out = ('import ShrinkProto2752\n' + src.replace(f'Dataset.B{depth}', f'Dataset.ClosedB{depth}')
               .replace('fieldAt 1029 ' + raw, new)
               .replace('def protos', 'open ShrinkProto2752 (restore)\ndef protos'))
        assert 'fieldAt 1029 ' not in out
        emit(dest, base+'Closed2752.lean', out)
        tokens = iter(re.findall(r'if i < (\d+)|0x[0-9a-f]+', tree))

        def prove(indent):
            k = next(tokens)
            if not k:
                return [indent + 'refine ShrinkProto2752.leaf i _ _ _ _ ?_',
                        indent + 'decide +kernel']
            result = [indent + f'refine ShrinkProto2752.fork i {k} (fun z => fieldAt 1029 z (i%64)) ?_ ?_']
            for _ in range(2):
                branch = prove(indent+'  ')
                branch[0] = indent + '· ' + branch[0][len(indent)+2:]
                result.extend(branch)
            return result

        proof = '\n'.join(prove('  '))
        assert next(tokens, None) is None and proof.count('decide +kernel') == len(words)
        old = f'Uniform2754.ChainCompact.Page.Dataset.B{depth}'
        bridge = f"""import {base}
import {base}Closed2752
import ShrinkProtoLeaf2752

namespace {ns}
set_option maxRecDepth 24000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 180000

theorem protos_eq (i : Nat) : protos i = {old}.protos i := by
  unfold protos {old}.protos
{proof}

theorem lookup_eq (k slot : Nat) : lookup k slot = {old}.lookup k slot :=
  protos_eq (base k + slot)

theorem read_eq (q u i : Nat) : read q u i = {old}.read q u i := rfl

#print axioms protos_eq
#print axioms lookup_eq
#print axioms read_eq
end {ns}
"""
        emit(dest, base+'Bridge2752.lean', bridge)


def saving(root, m, src):
    if 'ChainCompactStore' in m:
        return max(compact(src, n) for n in (4, 6))
    if 'FusionDepot' in m:
        return src.index('def domain') - src.index('def col0') - len('def store : Shelf := shelf n w table\n')
    if 'Fusion' in m and m.endswith('34Data'):
        side = 'Early' if 'Early' in m else 'Late'
        depot = (root / f'Uniform2754RimArithmeticFusionDepot{side}34.lean').read_text()
        pages = re.findall(r'^def page[0-9]+ : List Data := (.*?)(?=\ndef )', src, re.S | re.M)
        cols = re.findall(r'^def col[0-9]+ : List Data := (.*?)(?=\ndef )', depot, re.S | re.M)
        keys = [0, 1, 3, 1, 3] if side == 'Early' else [0, 1, 2, 1, 2]
        for page, i in zip(pages, keys, strict=True):
            assert page.strip() == cols[i].strip()
        replacement = ''.join(f'def page{j} := (List.range 35).map (shared (0,{i}))\n'
                              for j, i in enumerate(keys))
        return src.index('def pages') - src.index('def page0') - len(replacement)
    if m.endswith('LowMatrix'):
        prof = (root / 'Uniform2754PairedLowProfile17B9.lean').read_text()
        pattern = r'^  \| (\d+,\d+,\w+) => (.+)$'
        cells = re.findall(pattern, src, re.M)
        assert len(cells) == 96 and cells == re.findall(pattern, prof.split('def high')[0], re.M)
        start = src.index('  match k,d,i with')
        return len(src[start:src.index('def lit ')].encode()) - len(
            '  (capital registered 16 9 k d false i, slab registered 16 9 k d false i)\n')
    if m.endswith('EndExact78'):
        exps = [78-c-h for c in range(79) for h in range(79-c)]
        diff = 0
        d = 1020*32400**2
        for lit, e in zip(re.findall('0x[0-9a-fA-F]+', src), exps, strict=True):
            v, rem = divmod(int(lit, 16), d**e)
            assert rem == 0
            diff += max(0, len(lit)-len(f'({hex(v)} * {d}^{e})'))
        return diff
    pat = r'^def (\w+) : [^\n=]+:= (\(0x[^\n]+\))\ntheorem \1_eq : \1 = (.+?) := by decide \+kernel$'
    pairs = re.findall(pat, src, re.M)
    assert pairs, m
    return sum(len(old)-len(rhs) for _, old, rhs in pairs)



def tables(root, dest):
    rim = 'Uniform2754RimArithmetic'
    grid = rim + 'EndIntervalGrid34.lean'
    raw = (root / grid).read_text()
    a, b = raw.index('private def g00_0'), raw.index('theorem grid_shelf')
    emit(dest, grid, raw[:a] + raw[b:])
    for side in ('Early', 'Late'):
        name = rim + f'FusionDepot{side}34.lean'
        src = (root / name).read_text()
        pre = src[:src.index('def col0')]
        interface = src[src.index('def domain'):src.index('theorem available')]
        goal = src[src.index('theorem available'):].split(' := by')[0]
        end = src[src.index('#print axioms available'):]
        out = pre + interface + 'def store : Shelf := shelf n w table\n'
        emit(dest, name, out + goal + ' := fun _ _ _ _ => rfl\n' + end)

        name = rim + f'Fusion{side}34Data.lean'
        src = (root / name).read_text()
        saving(root, name[:-5], src)  # Compare all five pages with the depot.
        pre = 'import ShrinkDepot2752\nimport Uniform2754RimArithmeticEndIntervalBridge\n'
        pre += src[:src.index('def page0')]
        if side == 'Early':
            pre += raw[a:b]
            table, keys = '(Cap.lookup 3 n grid)', [0, 1, 3, 1, 3]
        else:
            table, keys = '(trim n)', [0, 1, 2, 1, 2]
        pre += f'def pageSource : Shelf := shelf n w {table}\n'
        for j, i in enumerate(keys):
            pre += f'def page{j} := ShrinkDepot2752.shelfPage n (pageSource (0,{i}))\n'
        rest = src[src.index('def pages'):]
        emit(dest, name, pre + rest.replace('def Q (b', '#print axioms rows_eq\ndef Q (b'))

    name = rim + 'EndExact78.lean'
    src = (root / name).read_text()
    powers = iter(78-c-h for c in range(79) for h in range(79-c))

    def factor(match):
        power = next(powers)
        d = 1020 * 32400**2
        q, r = divmod(int(match[0], 16), d**power)
        assert not r
        expr = f'({hex(q)} * {d}^{power})'
        return expr if len(expr) < len(match[0]) else match[0]

    out = re.sub('0x[0-9a-fA-F]+', factor, src)
    assert next(powers, None) is None
    assert len(src) - len(out) == saving(root, name[:-5], src)
    emit(dest, name, out)

    name = 'Uniform2754PairedLowMatrix.lean'
    src = (root / name).read_text()
    saving(root, name[:-5], src)  # Verify the 96 explicit keys.
    default = src.split('  | _,_,_ => ')[1].splitlines()[0]
    assert default == '(capital registered 16 9 k d false i,slab registered 16 9 k d false i)'
    emit(dest, name, src[:src.index('  match k,d,i with')] + '  ' + default + '\n'
         + src[src.index('def lit '):])

    pat = (r'^(def (\w+) : [^\n=]+:= )\(0x[^\n]+\)\n'
           r'(theorem \2_eq : \2 = (.+?) := )by decide \+kernel$')

    def reflexive(m):
        return f'{m[1]}{m[4]}\n{m[3]}rfl\n#print axioms {m[2]}_eq'

    names = ['DefShutTargetValues', 'DefShutSideValues', 'DefDoubleValues',
             'DefOneValues', 'EndLagValues', 'DefCenter', 'EndLastValues']
    for part, count in zip(names, [78, 78, 77, 78, 78, 79, 79], strict=True):
        name = rim + part + '.lean'
        src = (root / name).read_text()
        out, n = re.subn(pat, reflexive, src, flags=re.M)
        assert n == count, (name, n)
        emit(dest, name, out)


def audit_sizes(root, rows, rev):
    """Check a fixed inventory against a git tree and generated file sizes."""
    assert re.fullmatch('[0-9a-f]{40}', rev)
    tree = subprocess.check_output(['git', 'ls-tree', '-rl', rev, 'src'], text=True)
    sizes = {}
    for line in tree.splitlines():
        info, name = line.split('\t', 1)
        if name.endswith('.lean'):
            sizes[name[4:-5].replace('/', '.')] = int(info.split()[-1])
    assert len({r['module'] for r in rows}) == len(rows)
    for row in rows:
        m = row['module']
        assert re.fullmatch(r'[a-zA-Z0-9_.]+', m)
        if row['kind'] == 'main':
            size = sizes[m]
        else:
            assert row['kind'] == 'excluded' and m not in sizes
            size = (root / (m + '.lean')).stat().st_size
        assert size == int(row['bytes']), m


def rankings(root, tsv, rev=None):
    with tsv.open() as f:
        rows = list(csv.DictReader(f, delimiter='\t'))
    assert len(rows) == 9671 and sum(int(r['bytes']) for r in rows) == 542586301
    if rev is not None:
        audit_sizes(root, rows, rev)
    big = sorted(rows, key=lambda r: -int(r['bytes']))[:20]
    saved = 0
    for row in big:
        m = row['module']
        src = (root / (m+'.lean')).read_text()
        assert row['kind'] == 'excluded' and len(src.encode()) == int(row['bytes'])
        if 'Profile' not in m:
            delta = saving(root, m, src)
            saved += delta
            print(m, len(src.encode()), delta)
    slow = sorted(rows, key=lambda r: -Decimal(r['best_s'] or 0))[:20]
    for row in slow:
        m = row['module']
        fraction = 0.35 if 'StepG' in m else 0.2 if m.endswith('Data') else 0.15 if 'Stage' in m else 0.45
        minutes = float(row['best_s'])/60
        print(m, row['best_s'], row['peak_MiB'], f'{minutes:.2f}', f'{minutes*fraction:.2f}')
    print('other savings', saved)
    print('sum bytes', sum(int(r['bytes']) for r in big))
    print('sum seconds', sum(Decimal(r['best_s']) for r in slow))


def substitution(inventory):
    rows = list(csv.DictReader(inventory.open(), delimiter='\t'))
    top = sorted(rows, key=lambda r: -int(r['bytes']))[:20]
    names = {r['module'] for r in top}
    names.add('Uniform2754RimArithmeticEndIntervalGrid34')
    names.update(r['module'] for r in rows
                 if re.fullmatch('Uniform2754PairedLowProfile(17|28)B[79](OK|H[024]|L|W)', r['module']))
    old = {r['module']: int(r['bytes']) for r in rows if r['module'] in names}
    assert len(old) == len(names) == 35
    replacements = [m+'Closed2752' for m in sorted(names)
                    if not re.fullmatch('Uniform2754PairedLowProfile28B[79][LW]', m)]
    replacements += ['Shrink'+n+'2752' for n in ('Profile', 'Depot', 'ExactRows', 'Proto')]
    assert len(replacements) == len(old)
    new = sum(Path('src', m+'.lean').stat().st_size for m in replacements)
    saved = sum(old.values()) - new
    print('old', sum(old.values()), 'new', new, 'saved', saved)
    inventory_size = sum(int(r['bytes']) for r in rows)
    print('projected', inventory_size-saved)
    trim = {r['module']: int(r['bytes']) for r in rows if re.fullmatch(
        r'Uniform2754RimArithmeticFusion(Early|Late)34Trim(Block|Tree)\d+At\d+N\d+', r['module'])}
    assert len(trim)==525 and not names.intersection(trim)
    direct = [Path('src',m+'Closed2752.lean') for m in sorted(trim)]
    direct.append(Path('src/ShrinkTrim2752.lean'))
    direct_size = sum(p.stat().st_size for p in direct)
    diff = sum(trim.values())-direct_size
    print('Trim including roots',sum(trim.values()),'direct',direct_size,'difference',diff)
    print('combined projected',inventory_size-saved-diff)


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[1] == '--substitution':
        substitution(Path(sys.argv[2]))
        sys.exit(0)
    if len(sys.argv) == 4 and sys.argv[1] == '--stores':
        dest = Path(sys.argv[3])
        dest.mkdir()
        stores(Path(sys.argv[2]), dest)
        sys.exit(0)
    if len(sys.argv) == 4 and sys.argv[1] == '--tables':
        dest = Path(sys.argv[3])
        dest.mkdir()
        tables(Path(sys.argv[2]), dest)
        sys.exit(0)
    if len(sys.argv) == 4 and sys.argv[1] == '--emit':
        dest = Path(sys.argv[3])
        dest.mkdir()
        root = Path(sys.argv[2])
        profiles(root, dest)
        assert len(list(dest.glob('*.lean'))) == 4
        sys.exit(0)
    profiles(Path(sys.argv[1]))
    if len(sys.argv) in (3, 4):
        rankings(Path(sys.argv[1]), Path(sys.argv[2]), *sys.argv[3:])
