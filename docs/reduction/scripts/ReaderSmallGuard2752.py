"""Compare all depth-twelve guard leaves with a depth-ten table."""
import csv,re,sys
from decimal import Decimal as D
from hashlib import sha256
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import Uniform2754WorkerThreeColumns as C

text=C.page("CellCommon")
base=C.Q(*(int(re.search(r'guardBase1'+k+r' : ℕ := (\d+)',text)[1]) for k in ('Num','Den')))
g=C.guard_inputs(text)
digest=sha256()
for q in range(9,28):
    fees=C.guard_fees(q,*g,base)
    small=list(fees[0][0])
    for k in range(1,4):
        small.extend(fees[k][r][t] for t in range(5) for r in range(49))
    small.extend(fees[k][r][0] for k in range(4,9) for r in range(49))
    assert len(small)==985
    small+=[0]*39
    seen=set()
    for i in range(4096):
        k,t=divmod(i//49,5)
        r=i%49
        j=t if not k else i-240 if k<4 else 740+(k-4)*49+r if k<9 else 985
        assert 0<=j<1024 and small[j]==(fees[k][r][t] if k<9 else 0)
        seen.add(j)
        digest.update(f'{q} {i} {j} {small[j]}\n'.encode())
    assert seen==set(range(986))
print(digest.hexdigest())
raw=Path(sys.argv[1]).read_bytes()
assert sha256(raw).hexdigest()=='cad502af43e3f09f97cff8c3076365ffa4ee0718f67e2fbc71c75d20bf0c8ec8'
rows=[r for r in csv.DictReader(raw.decode().splitlines(),delimiter='\t')
      if r['retained']=='1' and re.fullmatch('Uniform2752FinalPProductGBankQ(9|1[0-9]|2[0-7])Defs',r['module'])]
print(len(rows),sum(D(r['cpu']) for r in rows),sum(max(0,D(r['user'])-3)+max(0,D(r['sys'])-D('6.40')) for r in rows))
