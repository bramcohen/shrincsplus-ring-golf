"""All-45 WSR283 wall and donor transfer constraints in microseconds."""
from pathlib import Path
base=60640995204
solo=9191854815
capacity=72000000000
priced=sum([8685100000,13347965000,3199815000,1636210261,2178650000,1927738418])
allowance=2*priced-base
over=base+solo+283*18800000-capacity
assert (allowance,over)==(1309962154,3153250019)
print('allowance excess gap',allowance,over,over-2*allowance)
sheet=Path('docs/reduction/ReaderResourceRows2752.md').read_text()
def cost(k):
    line,=[s for s in sheet.splitlines() if s.startswith(f'| W21.{k} |')]
    return int(line.split('|')[-2].strip().replace('−','-'))*10**6
y=-sum(map(cost,[65,66,71,74,75]))
e=cost(55)
assert (y,e)==(1030000000,20000000)
for name,extra in [('base',[]),('guard',[82]),('ten',[82,83]),('wide',[82,83,84]),('wideShift',[82,83,84,79])]:
    x=-sum(map(cost,[62,63,64,80]+extra))
    body=base-x-y+e
    cover=priced-x-y
    add=(body-2*cover+1)//2
    margin=x+2*y-2*e-over
    assert 4*add>=over-2*allowance+4*e
    print(name,body,cover,cover*10000//body,add,margin,margin*10**6//(2*cover))
