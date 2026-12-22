import Uniform2754LightRows

/-! UNTESTED. A numerical data module only needs the packed words and
two occupancy columns. Each check covers one triple of counts. -/
namespace Uniform2754.LightKernelWords
open Uniform2754.LightCost Uniform2754.LightRows

def readSlot (M : Words) (k e l s : Nat) (h : Bool) (t : Fin 4) :=
  let v := M e l h t
  if e+l ≤ 5 then AgeWords.read 512 s (AgeWords.read 14848 k v)
  else AgeWords.read 768 s (AgeWords.read 22272 k v)

def hit (c s g d : Nat) (h : Bool) (f : Fin 4 → Nat) :=
  if 3*h.toNat + min s 2 = g then
    if s = c then
      if d = 0 then f 0 + f 1 + f 2 + f 3 else 0
    else if hd : d < 4 then f ⟨d,hd⟩ else 0
  else 0

def cell (M : Words) (p : Nat → Nat → Nat) (k n e g d : Nat) :=
  let h := decide (3 ≤ g)
  sumTo (fun s => hit (k+n) s g d h fun t =>
    readSlot M k e (n-e) s h t * (p g 0 ^ s * p g 1 ^ (k+n-s))) (k+n+1)

def check (M : Words) (p : Nat → Nat → Nat) (k n e : Nat) (v : Nat → Nat → Nat) :=
  (List.range 6).all fun g => (List.range 4).all fun d =>
    v g d == cell M p k n e g d

#print axioms check
end Uniform2754.LightKernelWords
