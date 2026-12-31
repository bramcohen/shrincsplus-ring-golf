"""Rebuild the checked selection witnesses from the historical module interfaces."""
from argparse import ArgumentParser
from ast import literal_eval
from hashlib import sha256
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parents[3]
REFERENCE = 'e9265d769a2d8e403864204539ab85bf2c54eaa2'
PREFIX = 'Uniform2752RetainedSelectionTab'
COUNTS = {206:3862,207:3862,208:3862,209:3906,211:3906,214:3906,
          217:3950,220:3950,224:4262,225:4262,227:4262}
TYPE = 'List (List ℕ × List (ℕ × List ℕ))'


def keys(n, left):
    if n == 0:
        yield []
    else:
        for head in range(left+1):
            for rest in keys(n-1, left-head):
                yield [head]+rest


def generate(c):
    path = Path('src')/(PREFIX+str(c)+'.lean')
    raw = subprocess.check_output(['git','show',REFERENCE+':'+str(path)],cwd=ROOT)
    old = raw.decode()
    start, body = old.split(f'def tab{c} : {TYPE} := ')
    literal, checks = body.split('\n\ntheorem small')
    table = literal_eval(literal)
    assert [k for k,_ in table] == list(keys(8,4))
    assert sum(len(v) for _,v in table) == COUNTS[c]
    checks = 'theorem small'+checks
    poly = f'(Uniform2752InteriorBandTariff.polynomial TK 29 {c})'
    for target in [f'small{c} : small {poly} = true', f'table{c} : table {poly} = tab{c}']:
        assert 'theorem '+target+' := by decide +kernel\n' in checks
    assert start.startswith('import Uniform2752RetainedSelectionCheck\n')
    start = ('import Uniform2752RetainedSelectionCheck\nimport Mathlib.Tactic.Eval\n\n'
             + start[start.index('namespace '):])
    new = (start+f'def computeTab{c} : {TYPE} :=\n  table {poly}\n\n'
           +f'def tab{c} : {TYPE} := eval% computeTab{c}\n\n'
           +checks.replace('\nend ',f'\n#print axioms small{c}\n#print axioms table{c}\n\nend '))
    assert new.count('#print axioms') == 2
    assert re.findall(r'^theorem .+$',new,re.M) == re.findall(r'^theorem .+$',old,re.M)
    return path, raw, new.encode()


def main():
    if not __debug__:
        raise RuntimeError('enable assertions')
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--pilot',action='store_true')
    modes = parser.add_mutually_exclusive_group()
    modes.add_argument('--write',action='store_true')
    modes.add_argument('--check',action='store_true')
    args = parser.parse_args()
    before = after = 0
    for c in ([224] if args.pilot else COUNTS):
        path, raw, new = generate(c)
        output = ROOT/path
        if args.write:
            if output.exists() and output.read_bytes() not in (raw,new):
                raise ValueError(f'unexpected existing source at {path}')
            output.write_bytes(new)
        if args.write or args.check:
            assert output.read_bytes() == new, path
        before += len(raw)
        after += len(new)
        print(sha256(new).hexdigest(), path)
    print('raw bytes',before,after,'difference',before-after)


if __name__ == '__main__':
    main()
