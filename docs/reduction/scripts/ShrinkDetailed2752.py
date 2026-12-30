"""Re-encode Mean and Data. Pass private directory and output directory."""
import hashlib,re,sys
from pathlib import Path
src,out=map(Path,sys.argv[1:])
p='Uniform2754ChainDetailed'
def encode(q,z):
    w=0
    for i in range(q,0,-1):
        x=(z>>(160*i))%(1<<160)
        t=(x&-x).bit_length()-1 if x else 0
        v=x>>t
        b=v.bit_length()
        w=t+(b<<8)+(v<<16)+(w<<(16+b))
    a=w
    r=0
    for i in range(1,q+1):
        t=a%256
        b=(a>>8)%256
        r+=((a>>16)%(1<<b))<<(160*i+t)
        a>>=16+b
    assert a==0 and r==z
    return hex(w)

for old,new in [('Mean','Odds'),('Data','Bits')]:
    raw=(src/(p+old+'.lean')).read_text()
    d={(int(i),int(j)):int(z,16) for i,j,z in re.findall(r'\| (\d+), (\d+) => 0x(\w+)',raw)}
    assert len(d)==84
    for u in [16,32]:
        encode(28,d[u,28])
    ns=raw.split('namespace ')[1].splitlines()[0]
    pre=raw.split('def pack')[0]
    body=''
    for u in [16,32,64]:
        vals=','.join(encode(q,d[u,q]) for q in range(1,29))
        body+=f'def packed{u} : List Nat := eval% ShrinkDetailed2752.unpack [0,{vals}]\n'
    body+='def pack : Nat → Nat → Nat\n'
    for u in [16,32,64]:
        body+=f'  | {u}, q => packed{u}[q]?.getD 0\n'
    body+='  | _, _ => 0\n'
    tail='def v :'+raw.split('def v :')[1]
    tail=tail.replace('#print axioms direct',''.join(f'#print axioms width{u}\n' for u in [16,32,64])+'#print axioms direct')
    head='import ShrinkDetailed2752\n'
    text=head+pre+body+tail
    (out/(p+new+'.lean')).write_text(text)
    print(old,len(raw.encode()),len(text.encode()),hashlib.sha256(text.encode()).hexdigest())
    audit=head+f'import {p+old}\nnamespace {ns}\nnamespace Trial\n'+body+f"""end Trial
set_option maxRecDepth 25000
set_option maxHeartbeats 30000000
theorem same{old} : ∀ q : Fin 29,
    Trial.pack 16 q.val = pack 16 q.val ∧ Trial.pack 32 q.val = pack 32 q.val ∧
    Trial.pack 64 q.val = pack 64 q.val := by
  decide +kernel
#print axioms same{old}
end {ns}
"""
    (out/('ShrinkAuditDetailed'+old+'2752.lean')).write_text(audit)
