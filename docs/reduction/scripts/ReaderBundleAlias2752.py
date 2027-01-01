"""Price selected external names on the signer part of the 670-bundle plan."""
from pathlib import Path
from collections import Counter,defaultdict
from hashlib import sha256
import re
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ReaderDefaultProof2752 import signer

raw=Path(sys.argv[4]).read_bytes()
assert sha256(raw).hexdigest()=='fa0e90b5b2e47476065f425beed01024383e1675ded5b45c642fb497abcb68ce'
where={}
for line in raw.decode().splitlines():
    fields=line.split('\t')
    for module in fields[-1].split():
        assert module not in where
        where[module]=fields[0]
names={'RiscvZkvm.Rv64':['MachineState'],
       'BitVec':['ofNat','toNat_ofNat','eq_of_toNat_eq','toNat_add','toNat_add_of_lt','add_zero'],
       'Nat':['mod_eq_of_lt','add_comm','add_assoc','mul_comm','mul_assoc','sub_add_cancel','le_refl'],
       'List':['not_mem_nil','length_cons','append_assoc','mem_cons']}
data=dict(signer(*sys.argv[1:4]))
used=set()
counts=defaultdict(Counter)
for m,s in data.items():
    used.update(re.findall(r"[\w']+",s))
    if m not in where:
        continue
    s=re.sub(r'^/-((?:(?!/-|-/).)*?)-/[ \t]*\n','',s,flags=re.S|re.M)
    if '/-' in s or '-/' in s:
        continue
    for line in s.splitlines():
        if any(x in line for x in ('"',chr(96),'«')):
            continue
        line=line.split('--')[0].strip()
        if line.startswith(('import ','open ','namespace ','end ','set_option ','attribute ','#')):
            continue
        c=counts[where[m]]
        c['MachineState']+=len(re.findall(r':\s*MachineState(?![.\w\x27])',line))
        c.update(re.findall(r'(?<![.\w\x27])(?:BitVec|Nat|List)\.[A-Za-z_0-9]+(?![.\w\x27])',line))
labels=('z'+str(i) for i in range(10,100) if 'z'+str(i) not in used)
summary=Counter()
by=Counter()
digest=sha256()
for ns,items in names.items():
    for item in items:
        token=item if item=='MachineState' else ns+'.'+item
        label=next(labels)
        cost=len(f'open {ns} renaming {item} → {label}\n'.encode())
        for bundle,c in sorted(counts.items()):
            n=c[token]
            saved=n*(len(token)-len(label))-cost
            if saved>0:
                by[bundle]+=saved
                summary[ns,'commands']+=1
                summary[ns,'bytes']+=saved
                summary[ns,'hits']+=n
                digest.update(f'{bundle} {token} {label} {cost} {n} {saved}\n'.encode())
print(len(data.keys() & where.keys()),len(counts),len(by),summary)
print(sum(by.values()),digest.hexdigest())
for count in (5,10,15,20):
    print(count,sum(sorted(by.values(),reverse=True)[count:]))
