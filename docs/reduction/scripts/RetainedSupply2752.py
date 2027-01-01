"""Emit three alternate suppliers into a new directory. No Lean execution."""
from hashlib import sha1, sha256
from pathlib import Path
import re
import subprocess
import sys

src = Path(sys.argv[1]).resolve()
out = Path(sys.argv[2]) if len(sys.argv) > 2 else None
if out:
    out.mkdir(exist_ok=False)
base = 'Uniform2752Retained'
ends = [1,2,3,4,5,8,13,20,33]


def original(name, blob):
    data = (src/(name+'.lean')).read_bytes()
    assert sha1(f'blob {len(data)}\0'.encode()+data).hexdigest() == blob
    return data.decode()


def emit(name, text, before):
    proofs = r'^(?:private )?(?:theorem|lemma) .*'
    assert re.findall(proofs,text,re.M) == re.findall(proofs,before,re.M)
    assert before.count('decide +kernel') == text.count('decide +kernel')
    tag = {'Arithmetic':'theorem upper1_0_0','Donor':'def donorRow (','RankPacking':'def r0 :='}[name]
    assert text[text.index(tag):] == before[before.index(tag):]
    print(name,len(text.encode()),text.count('decide +kernel'),sha256(text.encode()).hexdigest())
    if out:
        (out/(base+name+'.lean')).write_text(text)


def payload(name):
    return subprocess.check_output([sys.executable,'-I','-B',str(Path(__file__).with_name(name+'2752.py')),
                                    str(src),'--emit'],text=True).splitlines()


a = original(base+'Arithmetic','1a741881290d1a9ffb79e9981bbeb0176de3e150')
d = original(base+'Donor','6e9fdc270465432fab30623c41f2758dcc592edb')
r = original(base+'RankPacking','dac1cd3e799181b5a390f45d1e1a27b49778d3b0')
original('Alias29Alphabet','21d0e0fc757c573723a6c367771f7d61d9278e72')
fees, headers, blocks = payload('RetainedFeeWord')
scale, = payload('DonorScale')
ev = 'import Mathlib.Tactic.Eval\n'
opt = 'set_option maxHeartbeats 0 in\nset_option maxRecDepth 100000 in\n'
new = ev+'import Uniform2752RetainedFeeWord\nimport Uniform2752RetainedDated\nimport Uniform2752RankFlag\n'+a
for i,k,f in re.findall(r'^def r(\d+) := cell poly(\d+) \d+ \d+ \d+ (.*?) t\d+',r,re.M):
    line = re.search(rf'^def t{i} .*',a,re.M)[0]
    n = line.count('0x')
    assert list(map(int,re.findall(r'i < (\d+)',line))) != []
    assert sorted(map(int,re.findall(r'i < (\d+)',line))) == list(range(1,n))
    new = new.replace(line,opt+f'''def leaves{i} : List Nat := eval% (List.range {n}).map (Uniform2752RankFlag.table {k} {f})
def t{i} (i : Nat) := leaves{i}.getD (min i {n-1}) 0''')
assert new.count('def leaves') == 14
fronts = {tuple(map(int,m[:3])):m[3] for m in re.findall(
    r'^def a(\d+)_(\d+)_(\d+) : Raw := .*?, (front\d+)⟩$',a,re.M)}
assert len(fronts) == 612
init = f'''private def inputs : Uniform2752RetainedFeeWord.Inputs :=
  ⟨dated, 0x{fees}, 0x{headers}, 0x{blocks}⟩
private def getRates (e : Nat) :=
  (List.range 68).map fun i =>
    let j := if i < 4 then i else (i+4)/2
    Uniform2752RetainedFeeWord.read inputs e j (decide (i ≥ 4 ∧ i%2 = 1))
'''
for e in ends:
    front = ','.join(fronts[e,j,b] for j in range(36) for b in range(1+(j>=4)))
    init += opt+f'''private def entries{e} : List (Nat × Nat × Nat) := eval% getRates {e}
def rates{e} (j : Nat) (b : Bool) : Raw :=
  let u := min j 35
  let i := if u < 4 then u else 2*u-4+b.toNat
  let x := entries{e}.getD i (0,0,0)
  ⟨x.1,x.2.1,x.2.2, [{front}].getD i 0⟩
'''
new = new[:new.index('def a1_0_0 ')]+init+new[new.index('def rates (e '):]
emit('Arithmetic',new,a)

donor = f'''private def scales : Nat := 0x{scale}
private def donors (e : Nat) :=
  (List.range 72).map fun i =>
    let j := i/2
    let b := decide (i%2 = 1)
    Uniform2752DonorScale.word (dated e j b) (rates e j b).prices scales e j b
'''
for e in ends:
    donor += opt+f'''private def words{e} : List Nat := eval% donors {e}
def donorRow{e} (j : Nat) (b : Bool) := words{e}.getD (2*j+b.toNat) 0
'''
emit('Donor',ev+'import Uniform2752RetainedArithmetic\n'+d[:d.index('-- Begin rows')]+donor+d[d.index('def donorRow ('):],d)

new = ev+r
for k in range(4):
    for m in range(16):
        key = f'{k}_{m}'
        old = re.search(rf'^def data{key} .*\ndef indices{key} .*',r,re.M)[0]
        new = new.replace(old,opt+f'''private def profile{key} : Nat × Nat := eval%
  (let p := Uniform2752RankFlag.build {k} {m}; (p.data,p.indices))
def data{key} := profile{key}.1
def indices{key} := profile{key}.2''')
emit('RankPacking',new,r)
