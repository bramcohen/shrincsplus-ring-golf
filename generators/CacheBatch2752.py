"""Share eval proposals and preserve the existing cache tree. Writes to a new directory."""
from pathlib import Path
from hashlib import sha256
import re
import subprocess
import sys

root=Path(__file__).resolve().parents[1]
rev='cee444f0abf4f09f2509f38dac20fcf8d441ef0a'
def git(*args):
    return subprocess.check_output(['git',*args],cwd=root)

inputs=sha256()
def read(name):
    s=git('show',rev+':src/'+name+'.lean')
    inputs.update(name.encode()+b'\0'+s+b'\0')
    return s.decode()

fast=read('Alias29FastRows')
formula=fast[fast.index('def central '):fast.index('def mulTerm ')]
formula=formula.replace('cnt b ','cnt table b ')
formula=re.sub(r'def (central|front\d\d|back\d\d|front|back) ',r'def \1 (table : Array Nat) ',formula)
formula=re.sub(r'=> ((?:front|back)\d\d)',r'=> \1 table',formula)
mod='CacheBatch2752'
helper="""import Alias29FastRows
import Mathlib.Tactic.Eval
namespace CacheBatch2752
open Alias29.FastRows (cap radix lookup multi base)
open Alias29.Alphabet (word digit)
set_option autoImplicit false
set_option linter.unusedVariables false

def index (n x y z w : Nat) := x + n*(y+n*(z+n*w))

def grid (b : Nat) : Array Nat := Id.run do
  let n := cap b + 2
  let mut a := Array.replicate (n^4) 0
  for j in [:radix b] do
    let v := word (lookup b) j
    let ix := index n (digit v 0+1) (digit v 1+1) (digit v 2+1) (digit v 3+1)
    let hit := a[ix]! + 1
    a := a.set! ix hit
  for axis in [:4] do
    let stride := n^axis
    for i in [stride:n^4] do
      if i / stride % n != 0 then
        let val := a[i]! + a[i-stride]!
        a := a.set! i val
  return a

def cnt (table : Array Nat) (b x y z w : Nat) :=
  table[index (cap b+2) x y z w]!

def charges (b : Nat) (table : Array Nat) : Array Int := Id.run do
  let n := cap b + 2
  let mut a := table.map fun v => (multi b v : Int)
  for axis in [:4] do
    let stride := n^axis
    for i in [:n^4] do
      if i / stride % n + 1 < n then
        let val := a[i]! - a[i+stride]!
        a := a.set! i val
  return a

""" + formula + """
def batch (b s m : Nat) (args : List (Nat × Nat × Nat)) : List Nat := Id.run do
  let table := grid b
  let pay := charges b table
  let n := cap b + 2
  let v := base^12
  let params := args.toArray
  let mut sums := Array.replicate params.size (0 : Int)
  for i in [:n^4] do
    let d := pay[i]!
    if d != 0 then
      let x := i%n
      let y := i/n%n
      let z := i/n/n%n
      let w := i/n/n/n
      let l := central table b v x y z w
      let f := front table s m b v x y z w
      let r := back table s m b v x y z w
      for j in [:params.size] do
        let (k,a,c) := params[j]!
        let val := sums[j]! + d * ((l^k * f^a * r^c : Nat) : Int)
        sums := sums.set! j val
  return sums.toList.map Int.toNat

end CacheBatch2752
"""
out={mod:helper}
cache=read('Alias29CachedRows')
old=len(cache.encode())
used={}
for name in re.findall(r'^import (Alias29Eval\d+)$',cache,re.M):
    s=read(name)
    old+=len(s.encode())
    nm='generated'+name[-4:]
    eqs=re.findall(r'code ((?:\d+ ){6})= \((0x[0-9a-f]+):Int\)',s)
    assert len(eqs)==s.count('code ')>0
    keys=[args.split() for args,_ in eqs]
    head=' '.join(keys[0][:3])
    assert all(' '.join(k[:3])==head for k in keys)
    params=', '.join('('+','.join(k[3:])+')' for k in keys)
    decl=f'def {nm} : List Nat := eval% CacheBatch2752.batch {head} [{params}]\n'
    t='import CacheBatch2752\n'+s.replace('theorem eval',decl+'theorem eval')
    for i,(args,val) in enumerate(eqs):
        k=','.join(args.split())
        rhs=f'(({nm}.getD {i} 0 : Nat) : Int)'
        assert k not in used
        used[k]=(val,rhs)
        t=t.replace(f'code {args}= ({val}:Int)',f'code {args}= {rhs}')
    assert '0x' not in t
    out[name]=t
def leaf(match):
    key,value=match.groups()
    v,rhs=used.pop(key)
    assert v==value
    return f'.entry ⟨false,{key}⟩ {rhs}'
cache,n=re.subn(r'\.entry ⟨false,([^⟩]+)⟩ \((0x[0-9a-f]+):Int\)',leaf,cache)
assert n==396 and not used
for nm in re.findall(r'^theorem (\w+)',cache,re.M):
    if '#print axioms '+nm+'\n' not in cache:
        cache=cache.replace('end Alias29.FastRows',f'#print axioms {nm}\nend Alias29.FastRows')
out['Alias29CachedRows']=cache
assert len(out)==63
digest=sha256()
for name,s in sorted(out.items()):
    digest.update(name.encode()+b'\0'+s.encode()+b'\0')
print(old,sum(len(t.encode()) for t in out.values()),n)
print(inputs.hexdigest(),digest.hexdigest())
assert inputs.hexdigest()=='9134fbaca904a4bbd22656528bce5d424517b70ff8dab61c0886406f0ccceab1'
assert digest.hexdigest()=='b368c8e51b1f2fab9985c9904eaa30fc002ee8bbffeac457efe4e6b588f01db4'
if len(sys.argv)==2:
    d=Path(sys.argv[1])
    d.mkdir()
    for name,t in out.items():
        (d/(name+'.lean')).write_text(t)
