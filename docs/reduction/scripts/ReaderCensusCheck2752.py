"""Compare reader positions to two pinned project censuses without summing alternatives."""
import subprocess
import re

def rows(commit, stem):
    path = f'{commit}:docs/reduction/{stem}2752.md'
    data = subprocess.check_output(['git', 'show', path]).decode()
    for line in data.splitlines():
        if line.startswith('| '):
            cells = [v.strip() for v in line.split('|')[1:-1]]
            if len(cells) == 9:
                yield cells

def check(reader,master,count,newer):
    source = [r for r in rows(reader, 'ReaderResourceRows') if r[0].startswith('W21.')]
    assert [r[0] for r in source] == [f'W21.{i:02}' for i in range(1,count+1)]
    targets = {}
    aliases = {'10.8.44':'W21.06', '10.8.36':'W21.07', '10.10.88':'W21.47', '10.8.19':'W21.52'}
    for row in rows(master, 'StepCensus'):
        if row[0] in aliases:
            k = aliases[row[0]]
        elif row[0].startswith('W21.'):
            k = row[0]
        elif match := re.match(r'(W21\.\d+) · ', row[1]):
            k = match[1]
        else:
            continue
        assert k not in targets, k
        targets[k] = row
    assert set(targets) == {r[0] for r in source}
    updates = {'W21.60':'ecdf0ce9d', 'W21.92':'3728d89cc', **newer}
    for r in source:
        k, _, stage, worker, risk, ref, gas, size, time = r
        t = targets[k]
        assert stage in ('2','3','4') and worker == 'astra-w21'
        assert risk.replace('medium','med') == t[6], k
        sha, file = ref.split()
        evidence = updates.get(k,sha)
        assert evidence in t[8] and file[:-3] in t[8], k
        if k in updates:
            subprocess.run(['git','merge-base','--is-ancestor',sha,evidence], check=True)
        if k == 'W21.52':
            assert (gas,size,time) == ('0','+291000','−240')
            assert t[3:6] == ['0']*3 and t[7]=='rejected' and 'excludes 291000 B and 240 s pilot' in t[8]
            continue
        if k == 'W21.44':
            assert gas == '−10891/1048576' and t[3] == '−10891 ticks'
            gas = t[3]
        assert [x.lstrip('+') for x in (gas,size,time)] == [x.lstrip('+') for x in t[3:6]], k
    print(len(source),len(targets),len(updates))

check('48f61e2469de7c5764eb1ed5160281cf52dfa840',
      'd15d56ab9343e125bdd8a24e137b4c9e07319272',109,{})
check('572f664c429a329d314e9605b61c3de561c56d01',
      '19369bcf00f2469a4ab9457bb8908ead434dfbb3',113,
      {'W21.109':'060b80020','W21.111':'d732e7153'})
