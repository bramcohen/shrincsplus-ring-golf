"""Generate endpoint and interval replacements. Pass private source and output directories."""
import ast
import hashlib
import math
from pathlib import Path
import re
import sys

src,out=map(Path,sys.argv[1:])
out.mkdir(exist_ok=True,parents=True)
base='Uniform2754RimArithmeticEnd'
ns='Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic'

def load(name):
    return (src/(name+'.lean')).read_text()

def ledgers(name):
    return [ast.literal_eval(s) for s in re.findall(r'def \w+ : Ledger := (\[.*?\]\])',load(name),re.S)]

def store(old,new,text,audit):
    original=load(base+old)
    print(old,hashlib.sha256(original.encode()).hexdigest(),hashlib.sha256(text.encode()).hexdigest(),
          len(original.encode()),len(text.encode()))
    (out/(base+new+'.lean')).write_text(text)
    (out/('ShrinkAudit'+old+'2752.lean')).write_text(audit)

nums,dens=ledgers(base+'Data')
prices,_=ledgers('Uniform2754HighSourceRollingSparseBook')
assert len(nums)==len(dens)==len(prices)==79
for i,(a,b,c) in enumerate(zip(nums,dens,prices)):
    assert len(a)==len(b)==len(c)==79-i
    for j,(x,y,v) in enumerate(zip(a,b,c)):
        g=math.gcd(v,2**128)
        assert (x,y)==((272861,3071728980000000) if (i,j)==(1,0) else (v//g,2**128//g))
        assert 0<=v*y-x*2**128<y

head=f'''import Mathlib.Tactic.Eval
import Uniform2754HighSourceRollingSparseBook
namespace {ns}
set_option maxRecDepth 30000
set_option maxHeartbeats 24000000
'''
body='''private def endpoints (top : Bool) : Ledger :=
  sparseReceipt.mapIdx fun c row => row.mapIdx fun h u =>
    if c == 1 && h == 0 then (if top then 272861 else 3071728980000000)
    else (if top then u else 2^128) / Nat.gcd u (2^128)

def endpointNums : Ledger := eval% endpoints true
def endpointDens : Ledger := eval% endpoints false
'''
audit='import '+base+'Data\n'+head+'namespace ExactTrial\n'+body+f'''
theorem sameNums : endpointNums = _root_.{ns}.endpointNums := rfl
theorem sameDens : endpointDens = _root_.{ns}.endpointDens := rfl
#print axioms sameNums
#print axioms sameDens
end ExactTrial
end {ns}
'''
store('Data','Seed',head+body+'end '+ns+'\n',audit)

candidate,=ledgers(base+'Exact78')
def row(m):
    n,c,v=m.groups()
    power=1070755200000**(78-int(n))
    original=ast.literal_eval(v)
    assert [z*power for z in original]==candidate[int(c)][:int(n)+1-int(c)]
    return f'private def output{n}_{c} : List ℤ := eval% intervalRow {n} {c}'

text,num=re.subn(r'private def output(\d+)_(\d+) : List ℤ := (\[.*?\])',row,load(base+'IntervalOutput'))
assert num==12
helper='''private def intervalRow (n c : ℕ) : List ℤ :=
  let d := 1070755200000^(78-n)
  ((lookup candidate78 c).take (n+1-c)).map fun x => Int.ofNat (x/d)

'''
text='import Mathlib.Tactic.Eval\n'+text.replace('def agreesAt',helper+'def agreesAt')
names=re.findall(r'^(?:private )?theorem (\w+)',text,re.M)
text=text[:text.index('#print')]+''.join('#print axioms '+x+'\n' for x in names)+'end '+ns+'.Fusion\n'
audit='import '+base+'IntervalOutput\n'+text[:text.index('def agreesAt')].replace(ns+'.Fusion',ns+'.Fusion.RowTrial')
for n in ('28','34'):
    audit+=text[text.index('private def output'+n+'_0'):text.index('private theorem checked'+n)]
    audit+=f'theorem sameOut{n} : out{n} = _root_.{ns}.Fusion.out{n} := rfl\n#print axioms sameOut{n}\n'
store('IntervalOutput','IntervalResult',text,audit+'end '+ns+'.Fusion.RowTrial\n')
