import Uniform2754CompleteMarkerRaw
namespace Uniform2754.MarkerRaw

abbrev Policy := Nat → Nat → Nat → Option Nat

def unitRow (U : Nat) : Row := [⟨0,0,0,U⟩]

def visitRow (s i k m : Nat) (P : Row) :=
  let grade := min k 7
  groupRow (s+i) grade (if i+1+grade+1 ≤ 4 ∨ grade = 0 then 0 else m) m P

def cutoff (s i : Nat) := if s+i+1 ≤ 34 then 8 else 7

def credit (s i k : Nat) := 2^(9-k) - 2^(9-cutoff s i)

def grades (s i low : Nat) := (List.range (cutoff s i)).filter fun k => decide (low ≤ k)

def packetRow (U s i low : Nat) : Nat → Nat → Row
  | 0,_ => unitRow U
  | l+1,g =>
    if g = 0 then unitRow U else
    (grades s i low).flatMap fun k =>
      let w := credit s i k
      scaleRow (min g w) g (visitRow s i k 1 (packetRow U s i low l (g-w)))

def stopAt (p : Policy) (j r g : Nat) : Option Nat :=
  if g = 0 then some 0 else if r = 0 then some ((p j r g).getD 0) else p j r g

def optionsAt (r w g : Nat) :=
  (List.range (r+1)).filter fun m => decide (m=0 ∨ (m-1)*w < g)

def orderedRow (U s i q : Nat) (p : Policy) : Nat → Nat → Nat → Nat → Row
  | 0,_,_,_ => []
  | fuel+1,j,r,g =>
    if 0 < g → j < cutoff s i ∧ g ≤ q * credit s i j then
      match stopAt p j r g with
      | some l => packetRow U s i j l g
      | none =>
        (optionsAt r (credit s i j) g).flatMap fun m =>
          visitRow s i j m (orderedRow U s i q p fuel (if m=r then j else j+1) (r-m)
            (g-m*credit s i j))
    else []

def slotRow (U s i q : Nat) (p : Policy) (r g : Nat) :=
  (if 0 < g ∧ ¬((0 < g → 1 < cutoff s i ∧ g ≤ q * credit s i 1) ∧
      stopAt p 1 r g = some 0) then visitRow s i 0 1 (unitRow U) else []) ++
  orderedRow U s i q p (cutoff s i+r+1) 1 r g

end Uniform2754.MarkerRaw
