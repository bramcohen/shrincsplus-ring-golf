"""Generate the finite-grid candidate and an isolated equality test."""
from pathlib import Path
from hashlib import sha256
import re
import sys

name = 'Uniform2754ChainWarmProofMini'
raw = (Path(sys.argv[1]) / (name+'Late.lean')).read_text()
head, rest = raw.split('def expected')
_, checks = rest.split('def bill')
checks = 'def bill'+checks.split('#print')[0]
grid = """
abbrev Grid := Array (Array Nat)

def cell (t : Grid) (n k : Nat) : Nat :=
  (t[n]?.getD #[])[k/4]?.getD 0

def fill (N code h : Nat) (v : Nat → Nat) (draws : Nat → Draw) (lower : Grid) : Grid :=
  (List.range (N+1)).foldl (fun (rows : Grid) n =>
    rows.push ((List.range 94).toArray.map fun j =>
      body code h v draws (cell lower) fixed n (cell rows (n-1)) (4*j))) #[]

def price (N : Nat) : Nat :=
  let B := 2^(64*N+32)
  let t4 : Grid := (List.range (N+1)).toArray.map fun n => Array.replicate 94 (fixed n)
"""
prev = 4
for h, args, low in re.findall(r'^def dx(\d+).* := row (.*) \(dx(\d+) B\) fixed$',head,re.M):
    assert int(low)==prev
    grid += f'  let t{h} := fill N {args} t{low}\n'
    prev = int(h)
assert prev==508
grid += '  cell t508 N 372\n\ndef expected : Nat → Nat\n'
grid += ''.join(f'  | {n} => eval% price {n}\n' for n in range(29))+'  | _ => 0\n'

def save(module, text):
    (Path('src')/(module+'.lean')).write_text(text)
    print(module,len(text.encode()),sha256(text.encode()).hexdigest())

save(name+'Grid','import Mathlib.Tactic.Eval\n'+head+grid+checks+
     ''.join(f'#print axioms checked{i}\n' for i in range(29))+'end WarmMini.Tail\n')
save('ShrinkMiniCompare2752', f'import {name}Late\nimport Mathlib.Tactic.Eval\n'+
     'namespace WarmMini.Tail\nset_option maxHeartbeats 150000000\nnamespace Trial\n'+grid+
     'end Trial\ntheorem expected_eq : (List.range 29).map Trial.expected =\n'+
     '    (List.range 29).map expected := rfl\n#print axioms expected_eq\nend WarmMini.Tail\n')
