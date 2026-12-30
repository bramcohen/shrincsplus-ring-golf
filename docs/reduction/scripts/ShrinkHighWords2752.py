"""Run from repo root with the directory of the original modules and suffixes."""
from pathlib import Path
from hashlib import sha256
import re
import sys

prefix = 'Uniform2754PairedHigh'
for suffix in sys.argv[2:]:
    new = {'Kernel':'Direct', 'Run':'Gen', 'MediumRun':'MediumGen'}[suffix]
    old = prefix + suffix
    raw = (Path(sys.argv[1]) / (old + '.lean')).read_text()
    q = 50 if suffix == 'MediumRun' else 73
    head, rest = raw.split('namespace ')
    ns, body = rest.split('\n', 1)
    body, end = body.rsplit('end ' + ns, 1)
    assert not end.strip()
    keys = re.findall(r'^def z(\w+) : Nat := 0x', body, re.M)
    assert len(keys) == {'Kernel':2, 'Run':11, 'MediumRun':13}[suffix]
    for key in keys:
        body = re.sub(r'^def z'+key+r' : Nat := 0x[0-9a-fA-F]+\n', '', body, flags=re.M)
        fn = ('g' if suffix == 'Kernel' or key == '11' else 'stage') + key
        body, count = re.subn(r'^def '+fn+r' := .*$', lambda m:
            m[0]+f'\ndef z{key} : Nat := eval% ShrinkHighWords2752.build {q} {fn}', body, flags=re.M)
        assert count == 1
    assert ' : Nat := 0x' not in body
    def save(name, content):
        (Path('src') / (name + '.lean')).write_text(content)
        print(name, len(content.encode()), sha256(content.encode()).hexdigest())
    def block(n):
        return f'import ShrinkHighWords2752\nnamespace {n}\n{body.rstrip()}\nend {n}\n'
    save(prefix + new, head + block(ns))
    def words(p):
        return '[' + ', '.join(p+'z'+k for k in keys) + ']'
    trial = 'Trial'+suffix
    save('ShrinkHighCompare'+suffix+'2752', f'import {old}\n'+block(ns+'.'+trial)+
         f'namespace {ns}\ntheorem match{suffix}Words :\n    {words(trial+".")} =\n    {words("")} := rfl\n'+
         f'#print axioms match{suffix}Words\nend {ns}\n')
