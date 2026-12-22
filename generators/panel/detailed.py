"""Rebuild the 84 exact integer charges and weighted root sum from the S9 archive."""
from pathlib import Path
from math import comb
import ast,sys

base=Path.cwd()
prices={}
if __name__ == "__main__":
    import struct
    from packing import key
    root=base
    lane=int(sys.argv[1])
    assert lane in (0,16)
    tags=dict(struct.iter_unpack('<QQ',(root/'tags.bin').read_bytes()))
    book={i:z for i,*z in struct.iter_unpack('<50I',(root/'prot.bin').read_bytes())}
    def read(x):return (x%4096)<<((x>>12)%256)
    for line in (root/'bank.txt').read_text().splitlines():
        q,u,*values=map(int,line.split())
        for k,scalar in enumerate(values):
            tag=tags.get(key(0,k,0,0,0,0,q,u))
            val=scalar
            if tag is not None:
                amp=read(tag>>20)
                z=book[k*4096+(tag>>40)][lane] if amp else 0
                val=min(scalar,(read(tag)<<20)+amp*z)
            assert 0<=val<2**160
            prices[u,q,k]=val
assert len(prices)==1302
raw=(base/'Alias29Pooled.lean').read_text().split('def bank (k : ℕ) : List ℕ :=')[1].split('def pooled')[0]
bank=[ast.literal_eval(row.split('then')[1].split('else')[0]) for row in raw.splitlines() if 'then' in row]
assert len(bank)==3
out=['''import Uniform2754ChainDetailedSum
namespace Uniform2754.ChainDetailed.S9
set_option maxHeartbeats 30000000
set_option maxRecDepth 25000
set_option exponentiation.threshold 65536

def pack : ℕ → ℕ → ℕ''']
certs=[]
for ix,u in enumerate((16,32,64)):
    total=0
    for q in range(1,29):
        digits=[prices[u,q,k] for k in range(q+1)]
        word=sum(v<<(160*k) for k,v in enumerate(digits))
        total+=bank[ix][q]*u**(28-q)*sum(comb(q,k)*(u-1)**(q-k)*v for k,v in enumerate(digits))
        out.append(f'  | {u}, {q} => 0x{word:x}')
    certs.append(f'theorem width{u} : raw v {ix} = {total} := by decide +kernel')
out.extend(['''  | _, _ => 0

def v : Prices := fun u q k => (pack u q >>> (160*k)) % 2^160
''', *certs, '''
def ceiling : ℚ := 12628380398337/10^9

theorem direct : amount v ≤ ceiling := by
  rw [amount,Fin.sum_univ_three,width16,width32,width64]
  decide +kernel
#print axioms direct
end Uniform2754.ChainDetailed.S9'''])
name='Data'
src='\n'.join(out)+'\n'
if lane==0:
    name='Mean'
    src=src.replace('.S9','.Mean').replace('12628380398337/10^9','26119892198136/10^9')
(base/f'Uniform2754ChainDetailed{name}.lean').write_text(src)
