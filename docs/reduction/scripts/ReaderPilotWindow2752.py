"""Integer microsecond tests under the serial two-core scenario."""
from pathlib import Path

sheet=Path('docs/reduction/ReaderResourceRows2752.md').read_text()
def value(x):
    return int(x.strip().replace('−','-'))
data={l.split('|')[1].strip():tuple(value(x) for x in l.split('|')[-3:-1])
      for l in sheet.splitlines() if l.startswith('| W21.') and int(l.split('.')[1][:2]) in (55,62,63,64,65,66,71)}
def group(keys):
    return tuple(sum(xs) for xs in zip(*(data[f'W21.{k}'] for k in keys)))
assert group([62,63,64])==(28000,-850)
assert group([65,66,71])==(55000,-830)
assert data['W21.55']==(-420000,20)
body=60640995204
period=18800000
budget=72000000000
pool=850000000
solo=830000000
extra=20000000
credit=pool+2*solo-2*extra
assert credit==2470000000
for d in [6774910000,8100130000,9191855000,19941022000]:
    print('D',d,'launch cap',(budget-body-d+credit)//period)
    for n in [189,283,371,499,529]:
        if d==9191855000 and n>=499 or d==19941022000 and n<499:
            continue
        baseline=body+d+n*period-budget
        room=credit-baseline
        need=max(0,(baseline+2*extra-pool+1)//2)
        per_mille=max(0,(1000*(baseline+2*extra)+pool+2*solo-1)//(pool+2*solo))
        print(n,baseline,room,need,per_mille)
print('TR14 ideal cap',(budget-68895733065+pool+solo-extra)//period)
