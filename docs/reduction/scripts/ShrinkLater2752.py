"""Run with excluded source directory and one or more of OneData, ScaleStage, ScaleTwo."""
import re
import sys
from pathlib import Path
from hashlib import sha256

p='Uniform2754RimArithmetic'
def save(m,s):
    (Path('src')/(m+'.lean')).write_text(s)
    print(m,len(s.encode()),sha256(s.encode()).hexdigest())

for name in sys.argv[2:]:
    raw=(Path(sys.argv[1])/(p+name+'.lean')).read_text()
    ns=raw.split('namespace ')[1].splitlines()[0]
    head='import Mathlib.Tactic.Eval\n'
    if name=='OneData':
        new='OneMade'
        deps='LinearBlock ScaleOne DefOne Column ScaleCenter'
        defs={'laterZero':(79,'columnStep centerPacked earlyCenter'),
              'laterOne':(78,'step centerPacked costPacked massOne 56 earlyCenter earlyOne')}
        aux="""open Pool
def earlyCenter (i : ℕ) := centerValues[i]?.getD 0
def earlyOne (i : ℕ) := oneGuardValues[i]?.getD 0
"""
    elif name=='ScaleStage':
        new='ScaleBuilt'
        deps='ScaleTwo DoubleStep DefDouble DefSide EndSecond'
        defs={'laterTwo':(77,'twoStep centerPacked massOne massDouble costOne lastPacked 56 g0 g1 lateTwo lateSide lateSide'),
              'laterSide':(78,'sideStep centerPacked sideOne 56 g0 g1')}
        aux="""open Pool
def lateTwo (i : ℕ) := twoGuardValues[i]?.getD 0
def lateSide (i : ℕ) := sideGuardValues[i]?.getD 0
"""
    else:
        assert name=='ScaleTwo'
        new='ScaleDuo'
        deps='ScaleMixed'
        defs={'twoGuardValues':(77,'fun c => eval twoWeights (fun a => (a:ℤ)^c) * 1020^(78-c-2)'),
              'sideGuardValues':(78,'fun c => eval sideWeights (fun a => (a:ℤ)^c) * 1020^(78-c-1)')}
        aux='open GuardPack Pool\n'
    head+=''.join('import '+p+d+'\n' for d in deps.split())
    body=aux
    for key,(n,f) in defs.items():
        line=f'def {key} : List ℤ := eval% (List.range {n}).map ({f})'
        body+=line+'\n'
        if name=='ScaleTwo':
            raw,count=re.subn('def '+key+r' : List ℤ := \[[^\]]+\]',line,raw)
            assert count==1
    if name=='ScaleTwo':
        raw=re.sub(r'^#print axioms .*\n','',raw,flags=re.M)
        reports=''.join('#print axioms '+t+'\n' for t in re.findall(r'^theorem (\w+)',raw,re.M))
        text='import Mathlib.Tactic.Eval\n'+raw.replace('end '+ns,reports+'end '+ns)
    else:
        text=head+f'namespace {ns}\n'+body+f'end {ns}\n'
    save(p+new,text)
    a,b=defs
    save('ShrinkCompare'+new+'2752',head+f'import {p+name}\nnamespace {ns}\nnamespace Trial{new}\n'+body+
         f'end Trial{new}\ntheorem same{new} : (Trial{new}.{a}, Trial{new}.{b}) = ({a}, {b}) := rfl\n'+
         f'#print axioms same{new}\nend {ns}\n')
