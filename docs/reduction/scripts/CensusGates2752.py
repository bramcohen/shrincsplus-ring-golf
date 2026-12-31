"""Independently sum the active rows in StepCensus2752. No build or measurement."""
from decimal import Decimal as D
from hashlib import sha256
from pathlib import Path
import csv
import re
import sys


def check(manifest):
    if not __debug__:
        raise RuntimeError('Enable assertions')
    assert sha256(manifest.read_bytes()).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    with manifest.open() as f:
        raw = sum(int(v['bytes']) for v in csv.DictReader(f,delimiter='\t'))
    doc = (Path(__file__).resolve().parents[1]/'StepCensus2752.md').read_text()
    summary = doc.split('## Resource totals')[1].split('| Stage |')[0]
    rows = {}
    for line in doc.splitlines():
        if not re.match(r'^\| (10|11|12)(?:\.\d+)* \|',line):
            continue
        row = re.split(r'(?<!\\)\|',line)[1:-1]
        row = [x.strip() for x in row]
        assert len(row) == 17 and row[0] not in rows
        rows[row[0]] = row

    def total(group, column):
        parts = [r for r in rows.values() if r[2] == group]
        assert parts
        for r in parts:
            assert not r[10].startswith('REJECTED') and r[4] and r[7]
            assert r[5] in ('low','med','high')
            if group.startswith('10.'):
                assert r[12] == '0'
        return sum(D(r[column].replace('−','-')) for r in parts)

    core = raw + total('10.8',13)
    added = total('10.9',13)
    full = core + added
    signer = [r for r in rows.values() if r[10] == "signer scenario"]
    assert len(signer) == 9 and all(r[12] == "0" for r in signer)
    cut = -sum(D(r[13]) for r in signer)
    assert sum(D(r[14]) for r in signer) == D("673.92")
    for x in (cut,full-cut,full-cut-2**25):
        assert str(x)+" " in summary, x
    pilots = total('10.8',14)
    cpu = total('11.6',14)
    idle = D(rows['12.6.2'][14])
    peak = D(rows['12.6.2'][15])
    assert rows['12.6.1'][10].startswith('REJECTED')
    assert D(rows['12.6.1'][15]) > 24
    for x in (core,2**25-core,added,full,full-2**25,pilots,peak,24-peak):
        assert str(x)+' ' in summary, x
    for x in (cpu,cpu/2,cpu/2-36000,(cpu+idle)/2,(cpu+idle)/2-36000):
        assert f'{x:.2f} ' in summary, x
    print('Selected source',core,'+',added,'=',full,'gap',full-2**25)
    print('Partial CPU',round(cpu,2),'redesign pilot ceilings',pilots)
    print('Modeled group headroom GiB',24-peak,'actual unknown')


if __name__ == '__main__':
    check(Path(sys.argv[1]))
