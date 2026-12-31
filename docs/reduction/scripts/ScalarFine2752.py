"""Prepare step 3 only for designated scalar cells, based on the whole-cell trial."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
import re
import subprocess

BASE = 'ef4b2500eb4d308cf51a2b24e04eb9c177b181bf'
ROOT = Path(__file__).resolve().parents[3]
P = 'Uniform2752FinalPProduct'
END = 'end Uniform2754.ChainDetailed.Product\n'
MARK = '/-- 244-bit backward scalar continuation'


def old(path):
    return subprocess.check_output(['git','show',BASE+':'+path], cwd=ROOT).decode()


def path(name):
    return 'src/'+P+name+'.lean'


def make(key):
    name = 'ScalarPiece'+key
    text = old(path(name))
    settings = text[text.index('set_option autoImplicit'):text.index(MARK)]
    source = text[text.index(MARK):text.index('#print axioms')]
    top = source.index('theorem blk0_ok_')
    ends = [source.index(f'theorem blk{b}_ok_') for b in range(11)]
    ends.append(source.index('theorem blk_all_ok_'))
    root = source.index('theorem root_ok_')
    proof = source.index('/-- Complete backward scalar certificate')
    val = name+'Val'
    radius = name+'Radius'
    blocks = [name+'Block'+str(b) for b in range(11)]
    out = {}

    def emit(part, imports, body):
        names = re.findall(r'^theorem (\w+) ', body, re.M)
        assert names
        header = ''.join('import '+P+i+'\n' for i in imports)
        probes = ''.join('#print axioms '+n+'\n' for n in names)
        out[part] = (header+f'\n-- W20 scalar measurement v2 {part}\n'+settings+
                     body.rstrip()+'\n\n'+probes+'\n'+END)

    emit(val, ['FullLowDefs'], source[:top])
    for b, part in enumerate(blocks):
        emit(part, [val], source[ends[b]:ends[b+1]])
    emit(radius, [val, 'Cell'+key+'Defs'], source[root:proof])
    emit(name, blocks+[radius], source[ends[-1]:root]+source[proof:])

    def core(part):
        return out[part].split(settings)[1].split('#print axioms')[0]

    joined = core(name)
    split = joined.index('/-- Complete backward scalar certificate')
    recovered = (core(val)+''.join(core(b)[:-1] for b in blocks[:-1])+core(blocks[-1])+joined[:split]+
                 core(radius)+joined[split:])
    assert recovered == source
    assert sum(t.count('decide +kernel') for t in out.values()) == 14
    assert 'decide +kernel' not in core(name)
    assert sum(t.count('def valT_') for t in out.values()) == 1
    pattern = r'^#print axioms (\w+)$'
    assert sorted(re.findall(pattern, text, re.M)) == sorted(re.findall(pattern, ''.join(out.values()), re.M))
    return out


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('keys', nargs='+')
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--write', action='store_true')
    mode.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('enable assertions')
    lake = old('lakefile.toml')
    files = {}
    keys = re.findall(r'"'+P+r'ScalarPiece(\d+_\d+)"', lake)
    assert len(keys) == 16 and set(args.keys) <= set(keys)
    assert len(args.keys) == len(set(args.keys))
    for key in sorted(args.keys):
        parts = make(key)
        name = 'ScalarPiece'+key
        anchor = f'  "{P}{name}",\n'
        assert lake.count(anchor) == 1
        added = ''.join(f'  "{P}{part}",\n' for part in sorted(parts) if part != name)
        lake = lake.replace(anchor, anchor+added)
        files.update({path(k):v for k,v in parts.items()})
    files['lakefile.toml'] = lake
    if args.write:
        for f, value in files.items():
            dest = ROOT/f
            if dest.exists() and dest.read_text() != value:
                assert dest.read_text() == old(f)
        for f, value in files.items():
            (ROOT/f).write_text(value)
    for f, value in files.items():
        if args.check or args.write:
            assert (ROOT/f).read_bytes() == value.encode()
        print(sha256(value.encode()).hexdigest(), f)


if __name__ == '__main__':
    main()
