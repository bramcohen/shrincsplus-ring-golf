"""Reconcile census limits and scenarios. Options never enter milestone counts."""
import csv
from decimal import Decimal as D
from hashlib import sha256
from pathlib import Path
import re
import sys


def check(manifest):
    if not __debug__:
        raise RuntimeError('Enable assertions')
    assert sha256(manifest.read_bytes()).hexdigest() == '430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13'
    with manifest.open() as f:
        raw = sum(int(v['bytes']) for v in csv.DictReader(f,delimiter='\t'))
    doc = (Path(__file__).resolve().parents[1]/'StepCensus2752.md').read_text()
    census, appendix = doc.split('\n## Options\n')
    summary = census.split('## Resource totals')[1].split('| Stage |')[0]
    steps, options = {}, {}
    for part,store in ((census,steps),(appendix,options)):
        for line in part.splitlines():
            if not line.startswith('| '):
                continue
            row = [x.strip() for x in re.split(r'(?<!\\)\|',line)[1:-1]]
            if store is steps:
                if len(row)<14:
                    continue
                if not re.fullmatch(r'\d+(?:\.\d+)*',row[0]):
                    continue
                assert row[-6] in ('measurement','proof')
            else:
                if line.startswith(('| id |','|---')):
                    continue
                assert len(row)==9 and row[7] in {'proposed','audited','queue-tested','adopted','rejected'},row
                assert row[2] in {'spend','buy','neutral','buy-time'} and row[8]
                if row[2] == "buy-time":
                    assert row[3] == "0" and D(row[4]) > 0 and D(row[5].replace("−", "-")) < 0, row
                elif row[3] == "0":
                    assert row[2] == "neutral", row
            assert row[0] not in store
            store[row[0]]=row
    assert not steps.keys() & options.keys()
    for key,row in steps.items():
        assert row[3] in ('0','1','2','3','4','5','6')
        seen = set()
        while key != '0':
            assert key not in seen, key
            seen.add(key)
            key = steps[key][2]
    assert '0' in steps
    proof = [r for r in steps.values() if r[-6]=='proof']
    table = census.split('| Stage | Evidence | Proof | Measurement | All |')[1].split('\n\n')[0]
    for stage in range(7):
        count = sum(int(r[3]) == stage for r in proof)
        heading, = (s for s in table.splitlines()
                    if s.startswith(f'| {stage} |') and len(s.split('|')) == 7)
        measured = sum(int(r[3]) == stage and r[-6]=='measurement' for r in steps.values())
        assert list(map(int,heading.split('|')[3:6])) == [count,measured,count+measured]
    blocked = [sum(int(r[3]) < cutoff for r in proof) for cutoff in range(1,5)]
    assert '| Blocking steps | '+' | '.join(f'{n:,}' for n in blocked)+' |' in census
    assert ('**Milestone D reached.**' in census) == (blocked[-1] == 0)
    runs = [k for k,r in steps.items() if r[-6]=='measurement']
    assert all(steps[k][3] in ('2','6') for k in runs)
    pending = sum(steps[k][3]=='2' for k in runs)
    assert f'**Run checks pending** {pending} of {len(runs)} ' in census
    assert len(runs)==124 and sum(int(k.split('.')[0])<10 for k in runs)==54
    assert f'**{len(steps)} steps**' in census and f'These {len(options)} options' in appendix

    def total(prefix, column):
        selected = [r for r in options.values() if r[1].startswith(prefix+' · ')]
        assert selected and all(r[7]!='rejected' and r[3]=='0' for r in selected)
        return sum(D(r[column].replace('−','-')) for r in selected)

    flagged = [r for r in options.values() if 'minifier overlap' in r[1]]
    for prefix,expected in [('Base',2585501),('Signer',765950)]:
        removed = -sum(int(r[4].replace('−','-')) for r in flagged if r[1].startswith(prefix+' · '))
        assert removed == expected and f'{removed:,} B' in appendix
    core = raw + total('Base',4)
    added = 11568931+14587+12288
    full = core + added
    cut = -total('Signer',4)
    assert total('Signer',5)==D('673.92')
    assert total('Base',5)==1198
    walk = -cut+2800228+10000-140000-120000-70000-40000-15000-380000
    small = -cut+1960785+121718+10000+25000-140000-35000-50000-25000-60000-58000-25000-15000-380000-10000
    assert options['10.8.19'][7]=='rejected'
    for n in (small,full+small-2**25,core,added,full,full-2**25,cut,full-cut-2**25,walk,full+walk-2**25):
        assert f'{n:,} B' in summary or f'{n:,} |' in summary,n
    extra = [options[f'10.8.{i}'] for i in (8,45,50,55,58,59)]
    bypass = options['10.10.46']
    assert all('minifier overlap' not in r[1] for r in extra+[bypass])
    assert -sum(int(r[4].replace('−','-')) for r in extra)==890481
    assert int(bypass[4].replace('−','-'))==-242769
    assert full+2585501+890481 == full-cut+2585501+890481+765950+242769 == 46911215
    worker = D('82506.79')+D('1325.22')+11623+D('2694.082932')+3920-D('42.53485')+12083+D('.53')
    worker += D('798.36')-D('460.80')-D('120.11')/81-D('3.61')
    for n in (worker,worker/2,worker/2-36000):
        assert f'{n:,.2f} ' in summary
    for i, price in enumerate(('96762.09','120752.34','83150.08','91474.87',
                               '67833.19','69580.09','80906.19'), 1):
        row, = (line for line in summary.splitlines() if line.startswith(f'| TR{i} ·'))
        delta = D(price) - round(worker, 2)
        assert f'{delta:+,.2f}'.replace('-', '−') in row and f'{D(price):,.2f}' in row
    peak = D('19.924')+4
    for n in (peak,24-peak):
        assert str(n)+' GiB' in summary
    print(len(steps),'steps including',len(runs),'run checks,',len(options),'separate options')
    print('Source',full,'baseline,',full-cut,'signer,',full+walk,'with Walk')
    print('Partial CPU',round(worker,2),'modeled GiB',peak,'measured peak unknown')


if __name__ == '__main__':
    check(Path(sys.argv[1]))
