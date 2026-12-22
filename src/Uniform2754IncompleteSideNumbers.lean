import Uniform2754IncompleteSideEval

namespace Uniform2754.SideEval

def radius (b : Nat) := b - (b &&& (b-1))

def start (b : Nat) := b - 2 * radius b

def count (L stop j x i : Nat) :=
  let half := 2^(10-j+i)
  let span := 2*half
  let width := L*2^i+1
  let offset := (2*x*half % 2049 + 2049 - (half + stop*2^i + 1024) % 2049) % 2049
  if 2049 ≤ span then width else
    min (width-offset) span + min width (offset+span-2049)

def paid (L stop j x : Nat) : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | fuel+1,i,c =>
    let rate := 2^(j-i)
    let hits := count L stop j x i
    if c ≤ hits ∨ j ≤ i then c*rate else
      hits*rate + paid L stop j x fuel (i+1) (c-hits)

def base (j x p : Nat) : Nat × Nat :=
  let d := min x (1024-x)
  if j = 10 ∧ d < 512 then
    let den := max 24 (2^(1+Nat.log2 (2*d+1)))
    (p*den+1000,1000*den)
  else if j < 10 ∧ (x = 0 ∨ x = 2^j) then
    let half := 2^(10-j)
    (p*max half 24,1000*half)
  else (p,1000)

def fee (m L h c p stop b value : Nat) :=
  let j := 10-(radius b).log2
  let x := b / (radius b) / 2
  let u := paid L stop j x h 0 c
  let a := base j x p
  let den := a.2 * 2048 * p
  if m ≤ j then (a.1 * (2048*p+u*1000) * value + den - 1) / den else 0

def side (m L h c p gap stop scale : Nat) :=
  evaluate start (fee m L h c p stop) gap stop scale

end Uniform2754.SideEval
