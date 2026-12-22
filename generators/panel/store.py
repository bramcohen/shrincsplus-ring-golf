"""Generate a shared typed Store. All offsets are implicit dense local ranks."""
from packing import key
from pathlib import Path
import struct,sys
root=Path(sys.argv[1])
tags=dict(struct.iter_unpack('<QQ',(root/'tags.bin').read_bytes()))
book={i:z for i,*z in struct.iter_unpack('<50I',(root/'prot.bin').read_bytes())}
def pack(xs,bits):
    assert all(0<=x<2**bits for x in xs)
    n=sum(x<<(bits*i) for i,x in enumerate(xs))
    assert all((n>>(i*bits))%2**bits==x for i,x in enumerate(xs))
    return n
def branch(values):
    if len(values)==1:return str(values[0][1])
    m=len(values)//2
    return f'(if i < {values[m][0]} then {branch(values[:m])} else {branch(values[m:])})'
def table(name,xs,bits,chunk):
    assert len(xs)
    chunks=[(j,hex(pack(xs[j:j+chunk],bits))) for j in range(0,len(xs),chunk)]
    return f'def {name} (i : ℕ) := fieldAt {bits} {branch(chunks)} (i%{chunk})\n'
def states(q,b):
    if b==0:
        for k in range(9):yield k,0,0,0,0
        return
    for high in range(1+int(b>=3)):
        c=min(q,9)-high
        for k in range(c+1):
            for x in range(c+1-k):
                for y in range(c+1-k-x):
                    for h in range(c+1-k-x-y if b>1 else 1):
                        yield k,x,y,h,(c+1-k-x-y-h if high else 0)
def name(j):return 'Uniform2754ChainCompactStore'+('Root' if not j else str(j))
ns='Uniform2754.ChainCompact.Page.Dataset'
head='set_option maxRecDepth 9000\nset_option maxHeartbeats 7000000\nset_option exponentiation.threshold 180000\n'
for b in range(11):
    values=[];offsets=[];shapes=[];shapeoffsets=[]
    for q in range(1,29):
        for u in ((16,32,64) if b<5 else (16,)):
            offsets.append(len(values))
            for k,x,y,h,w in states(q,b):
                code=key(b,k,x,y,h,w,q,u)
                v=tags.pop(code,None)
                if v is not None and (v>>20)%2**20:
                    assert (b*16+k)*4096+(v>>40) in book
                values.append(0 if v is None else v+2**52)
    for k in range(9):
        shapeoffsets.append(len(shapes))
        first=(b*16+k)*4096
        i=0
        while first+i in book:
            shapes.append(pack(book.pop(first+i),21))
            i+=1
    text=f'import Uniform2754ChainCompactPages\nnamespace {ns}.B{b}\n'+head
    text+=table('tags',values,53,512)+table('protos',shapes or [0],1029,64)
    text+=table('starts',offsets,24,128)+table('base',shapeoffsets,20,16)
    idx='((q-1)*3+(if u=16 then 0 else if u=32 then 1 else 2))' if b<5 else '(q-1)'
    text+=f'def read (q {"u" if b<5 else "_u"} i : ℕ) := tags (starts {idx}+i)\n'
    text+=f'def lookup (k slot : ℕ) := protos (base k + slot)\nend {ns}.B{b}\n'
    if not b:
        text+=f'namespace {ns}\ndef root (q u : ℕ) : Store := ⟨fun _ => B0.read q u,fun _ => B0.lookup⟩\nend {ns}\n'
    Path(name(b)+'.lean').write_text(text)
    print(b,len(values),len(shapes),len(text.encode()),flush=True)
assert not tags and not book
