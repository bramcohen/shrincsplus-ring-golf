"""Emit the small-load proof tables from numeric witness rows."""
from pathlib import Path
from itertools import product
import json
import lzma
import re

BASE = Path(__file__).resolve().parent
PRE = "Uniform2754ChainPrefixProof"
KERNEL = "Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel"


def rows(name):
    return json.loads(lzma.decompress((BASE / (name + ".json.xz")).read_bytes()))


def save(name, text):
    Path(PRE + name + ".lean").write_text(text)


def decks():
    coefficients = rows("deck")
    for q in (3, 6):
        prices = {}
        for b,e,l,i,o,t,data in coefficients:
            if e+l > q:
                continue
            values = [(k,j,int(x,16)) for k,row in enumerate(data[:q-e-l+1])
                      for j,x in enumerate(row)]
            radix = 1 + sum(x for _,_,x in values)
            slab = sum(x*radix**(j+(q+1)*k) for k,j,x in values)
            prices[b,e,l,i,o,t] = (radix,slab)
        for index in (range(1,5) if q == 3 else range(6)):
            deck(q,index,prices)


def deck(q,index,prices):
    root=KERNEL
    u,b=[(16,0),(16,1),(32,1),(64,1),(16,2),(16,8)][index]
    namespace=root+f'.Block{index}N{q}'
    name=f'B{index}N{q}'
    def module(imports,body):
        return '-- LowDeck\n'+''.join(f'import Uniform2754ChainPrefixProof{imp}\n' for imp in imports)+f"""namespace {namespace}
set_option maxHeartbeats 250000000
set_option exponentiation.threshold 500000
set_option maxRecDepth 32000
set_option Elab.async false
"""+body+f'end {namespace}\n'
    def data(e,l):
        terms=[]
        for i,o,t in product(range(2),range(2),range(3)):
            R,Z=prices.get((index,e,l,i,o,t),(1,0))
            if (R,Z)!=(1,0):
                terms.append(f'if i={str(bool(i)).lower()} ∧ o={str(bool(o)).lower()} ∧ t={t} then ({hex(R)},{hex(Z)}) else')
        return '\n  '.join(terms+['(1,0)'])
    pairs=[(e,l) for e in range(q+1) for l in range(q-e+1)]
    lookup='def table : Deck := fun e l i o t =>\n  '
    for e,l in pairs:
        lookup+=f'if e={e} ∧ l={l} then row{e}x{l} i o t else\n  '
    lookup+='(1,0)\n'
    base=''.join(f'def row{e}x{l} (i o : Bool) (t : ℕ) : ℕ × ℕ :=\n  {data(e,l)}\n' for e,l in pairs)
    base+=lookup+f"""def Correct (e l : ℕ) := ∀ (i o : Bool) (t : Fin 3),
  table e l i o t.val =
    (radixFor {u} {b} e l ({q}-(e+l)) i o t, slab {u} {b} e l ({q}-(e+l)) i o t)
"""
    save('Deck'+name,module(['MatRow'],base))


def leanlist(items,kind):
    fields=[]
    for flag,*key,value in items:
        if (len(key)==7) != (kind=='kept'):
            continue
        word=','.join(map(str,key))
        if kind=='kept':
            word='⟨'+word+'⟩'
        fields.append(f'({str(bool(flag)).lower()},{word},{value})')
    return '[\n  '+',\n  '.join(fields)+'\n  ]'


def trace(width,data):
    prefix=PRE
    n=3
    scalar=int(data["result"],16)
    cells={}
    states={}
    for key,value in data.items():
        if key.startswith('w'):
            cells[int(key[1:3]),int(key[4:])]=value
        elif key.startswith('v'):
            cells[None,int(key[1:])]=value
        elif key.startswith('cuts'):
            states[int(key[4:])]=value
    ns=f'Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Trace{n}U{width}'
    src=f"""import Uniform2754ChainPrefixProofSparseRun
namespace {ns}
set_option maxRecDepth 32000
set_option maxHeartbeats 60000000
set_option linter.unusedVariables false
def result : ℕ := {hex(scalar)}
"""
    def cellname(p,b):return f'v{b}' if p==None else f'w{p}b{b}'
    for (p,b),items in cells.items():
        name=cellname(p,b)
        src+=f"def {name} : Fine × Pool := ({leanlist(items,'kept')},{leanlist(items,'other')})\n"
    src+='def main : Cache := fun b =>\n  '+''.join(f'if b={b} then v{b} else\n  ' for b in range(8))+'([],[])\n'
    src+='def partials (p : Fin 44) : Cache := fun b =>\n  '+''.join(f'if p.val={p} ∧ b={b} then w{p}b{b} else\n  ' for p,b in cells if p is not None)+'([],[])\n'
    for b in range(11):src+=f"def cuts{b} : Fine := {leanlist(states[b],'kept')}\n"
    src+='def cuts : Switches := fun b i w =>\n  '+''.join(f'if b={b} then (fineFind i w cuts{b}).getD 0 else\n  ' for b in range(11))+'0\n'
    src+=f"""theorem root : opening {width} {n} (loadStep main 0) = some result := by decide +kernel
#print axioms root
end {ns}
"""
    save(f'Trace3U{width}',src)


def page(pairs):
    keys=[k for k,_ in pairs]
    if keys != sorted(set(keys)):
        raise ValueError("unsorted or duplicate page keys")
    values=[int(v,16) for _,v in pairs]
    def pack(items):
        width=max(1,max(items,default=0).bit_length())
        return width,hex(sum(x<<(width*j) for j,x in enumerate(items)))
    a,k=pack(keys)
    b,v=pack(values)
    return f'⟨{len(keys)},{a},{b},{k},{v}⟩'


def literal(data):
    if isinstance(data,str):
        return data
    if len(data)==1:
        return page(data[0])
    fine,pool=data
    return '⟨'+page(fine)+',\n  '+page(pool)+'⟩'


def template(name,values):
    s=(BASE/(name+'.in')).read_text()
    save(name,re.sub(r'@(\w+)@',lambda m: values[m[1]],s))


def block(name,d):
    q,u=map(int,re.search(r'(\d)U(\d+)',name).groups())
    short=name.startswith('LeanOnly')
    k=[16,32,64].index(u)
    ns=KERNEL+'.Sparse.Index.'+name
    imports=[f'IndexEnd{q}','SparseFinish','DeckB0N6Ready',f'DeckB{k+1}N6Ready','DeckB4N6','DeckB5N6']
    text='import Uniform2754ChainFootprintRollFastTrial6\n' if short else ''
    text+=''.join(f'import {PRE}{a}\n' for a in imports)+f"""namespace {ns}
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000000
set_option maxRecDepth 42000
set_option exponentiation.threshold 20000000
set_option Elab.async false
"""
    source=Path(PRE+f'Trace3U{u}Deck.lean').read_text().split('def useDeck')[1].split('#print')[0]
    text+='def useDeck'+source.replace('N3','N6').replace('table 3 ','table 6 ').replace('useDeck j) 3 ','useDeck j) 6 ')+'\n'
    if q==4:
        text+='def cut : Switches := fun _ _ _ => 0\n'
    else:
        text+=''.join(f"def d{b} : Page := {d[f'd{b}']}\n" for b in range(8))+'\n'
        expr=''.join(f'if b={b} then d{b} else ' for b in range(7))+'d7'
        text+=f'def cut : Switches := fun b i w => (query ({expr}) point rank (i,w)).getD 0\n'
    text+=f"""def result : ℕ := {d['result']}
def terminals := End{q}.terminals
def seedPage (p : Fin 44) := allowRounded {q} (terminals p)
"""
    for b in range(7 if short else 0,8):
        text+=f"def v{b} : Block := {d[f'v{b}']}\n"
    if short:
        text+='def main : Cache := fun _ => v7\n'
    else:
        text+='def main : Cache := fun b =>\n'+''.join(f'  if b={i} then v{i} else\n' for i in range(7))+'  v7\n'
    for p in range(36,44):
        for b in range(8,p//4):
            tag=f'v{b}x{p}'
            text+=f'def {tag} : Block := {d[tag]}\n'
    text+='def tails (p : Fin 44) : Cache := fun b =>\n'
    for p in range(36,44):
        v=f'v8x{p}' if p<40 else f'(if b=8 then v8x{p} else v9x{p})'
        text+=f'  if p.val={p} then {v} else\n'
    text+=('  v7\n' if short else '  v0\n')+f'def joint := Flexible.meetIndex {u} {q} seedPage tails\n'
    if short:
        text+='set_option maxRecDepth 64000\nset_option maxHeartbeats 800000000\n'
        proof='fromSix' if u==16 else 'fromSeven'
        if u==16:
            text+='set_option exponentiation.threshold 20000000\nset_option Elab.async false\n\n'
        text+=f"""theorem {proof} : opening {u} {q} (Roll.run {u} {q} 6 useDeck cut 7 12 (readRows v7) 7) = some result := by
  rw [← Roll.fast_eq]
  decide +kernel
#print axioms {proof}
"""
        if u!=16:
            text+='\n'
    else:
        text+=f"""theorem origin : opening {u} {q} (loadStep main 0) = some result := by decide +kernel
#print axioms origin
#print axioms useDeckOK
"""
    save(name,text+f'end\nend {ns}\n')


def main():
    decks()
    for name,data in rows('trace').items():
        trace(int(name.split('U')[1]),data)
    for name,data in rows('blocks').items():
        values={key:literal(v) for key,v in data.items()}
        if name.startswith('Index'):
            template(name,values)
        else:
            block(name,values)
    for name,values in rows('steps').items():
        width=1 if name=='OpenMinimum' else 2
        template(name,{'steps':'0x'+''.join(f'{x:0{width}x}' for x in reversed(values))})


if __name__=='__main__':
    main()
