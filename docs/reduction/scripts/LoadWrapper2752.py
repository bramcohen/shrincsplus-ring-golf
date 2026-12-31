"""Reconcile the additional legacy wrappers against the public LC selection and S."""
import csv
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ref = '080ae0e8d077220c40628abd01ec4af46eb0b5ae'
pin = 'cae8a714ff12afbe5e04d2c7ca754b8be88a2c0f'


def blob(name):
    return subprocess.check_output(['git', 'show', name])


def expand(line):
    brace = re.search(r'\{([^{}]+)\}', line)
    if brace is None:
        yield line
    else:
        for alt in brace[1].split(','):
            yield from expand(line[:brace.start()] + alt + line[brace.end():])


def main(path):
    raw = Path(path).read_bytes()
    assert sha256(raw).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    sizes = {r['module']: int(r['bytes']) for r in csv.DictReader(raw.decode().splitlines(), delimiter='\t')}
    note = blob(ref + ':docs/reduction/ReaderLoadCut2752.md').decode().split('## Exact selection')[1]
    whole = {n for block in re.findall(r'```text\n(.*?)```', note, re.S)
             for line in block.split() for n in expand(line)}
    mixed = dict(re.findall(r'^\|(\w+)\|([\d–, ]+)\|', note, re.M))
    assert mixed['FinalBudget'] == '44–52, 54' and '**36–54**' in note
    mixed['FinalBudget'] = '36–54'
    assert len(whole) == 124 and len(mixed) == 20 and whole.isdisjoint(mixed)
    load = {n for n in whole if n.startswith('Load')}
    assert len(load) == 106 and sum(sizes['Uniform2754'+n] for n in load) == 887283
    digest = sha256()
    gross = counted = overlap = 0
    skipped = set()
    for n in sorted(whole.union(mixed)-load):
        m = 'Uniform2754' + n
        data = blob(pin + ':src/' + m + '.lean')
        if len(data) != sizes[m]:
            skipped.add(n)
            print('size mismatch', n, len(data), sizes[m])
            continue
        lines = data.splitlines(True)
        if n in mixed:
            selected = set()
            for part in mixed[n].split(', '):
                ends = list(map(int, part.split('–')))
                assert 1 <= ends[0] <= ends[-1] <= len(lines)
                selected.update(range(ends[0], ends[-1]+1))
            lines = [line for i,line in enumerate(lines,1) if i in selected]
        chunk = b''.join(lines)
        lines = re.sub(rb"/-.*?-/", b"", chunk, flags=re.S).splitlines(True)
        cleaned = b"".join(lines)
        assert b'/-' not in cleaned and b'-/' not in cleaned, n
        body = b''.join(line for line in lines if line.strip() and b'--' not in line and
                        not line.startswith((b'import', b'open', b'namespace', b'end', b'section',
                                             b'noncomputable', b'set_option', b'#')))
        gross += len(chunk)
        counted += len(body)
        if n.startswith("PairedLow"):
            overlap += len(body)
        digest.update(m.encode()+b'\n'+body)
        print(n, len(chunk), len(body))
    assert skipped == {'Limited', 'RaisedLedger', 'Remaining', 'RetainedLedger', 'TightLedger'}
    assert (gross, counted, overlap) == (60879, 45886, 543)
    print('gross, counted, digest', gross, counted, digest.hexdigest())


if __name__ == '__main__':
    main(sys.argv[1])
