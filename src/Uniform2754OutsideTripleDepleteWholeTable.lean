import Mathlib.Tactic.Eval
import Uniform2754OutsideTripleDepleteWholeProbe

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
set_option autoImplicit false
set_option maxHeartbeats 35000000
set_option maxRecDepth 25000

namespace ProbeRows

def pack (w : ℕ) (xs : List ℕ) := xs.foldr (fun x s => x + (s <<< w)) 0

def relevant (b : ℕ) : List (ℤ × ℕ) :=
  (List.range 10).flatMap fun i =>
    (List.range (2^i+1)).filterMap fun x =>
      let l : ℤ := (2*(x:ℤ)-1)*2^(9-i)
      let z := ((2*x+1)*2^(9-i)+15)/16
      if l < (16*(b:ℤ)+37) ∧ b < z then some (l,z) else none

def kids (xs : List (ℤ × ℕ)) (p : ℕ) :=
  xs.filter fun e => decide (p = 0 ∨ 16*((p-1:ℕ):ℤ)+37 ≤ e.1 ∨ e.2 < p)

private def mark (seen : List (ℕ × ℕ)) (b : ℕ) :=
  let r := relevant b
  let prev := seen.filter fun s => s.1 == b
  let jumps := r.filter fun e => decide (e.2 < 62) && prev.any (fun s => !(kids [e] s.2).isEmpty)
  seen ++ (jumps.map fun e => (e.2,b+1)).eraseDups

private def proposed : List ℕ :=
  let seen := (List.range 62).foldl mark [(0,0)]
  (List.range 62).foldr (fun b (rows : List ℕ) =>
    let r := relevant b
    let cost := fun z : ℕ => if z ≥ 62 then 2^48 else
      (rows.getD (z-b-1) 0 >>> (49*(b+1))) % 2^49
    let price := fun p => if (b,p) ∈ seen then
        min (2^48) ((41*((kids r p).map fun e => cost e.2).sum+2047)/2048)
      else 2^48
    pack 49 ((List.range 62).map price) :: rows) ([] : List ℕ)

#print axioms pack
#print axioms relevant
#print axioms kids
end ProbeRows

noncomputable section
def wholeRow (b : ℕ) : ℕ := (eval% ProbeRows.proposed).getD b 0

def wholeFee (b p : ℕ) : ℕ :=
  if b < 62 then (wholeRow b >>> (49*p)) % 562949953421312 else scale

def wholeEligible (p : ℕ) (e : Token) := p=0 ∨ ¬WholeHits (p-1) e
instance (p : ℕ) (e : Token) : Decidable (wholeEligible p e) := by unfold wholeEligible; infer_instance

def wholeDue (b p : ℕ) (e : Token) : ℕ :=
  if wholeEligible p e then wholeFee (wholeJump e) (b+1) else 0

def wholeRelevant (b : ℕ) := tokens.filter fun e => decide (WholeHits b e)

def wholeStep (b p : ℕ) : Prop :=
  wholeFee b p = scale ∨
    41 * ((wholeRelevant b).map (wholeDue b p)).sum ≤ 2048 * wholeFee b p
instance (b p : ℕ) : Decidable (wholeStep b p) := by unfold wholeStep; infer_instance

theorem wholeTable : ∀ b : Fin 62, ∀ p : Fin 62, wholeStep b.val p.val := by decide +kernel
theorem wholeInitial : 1000 * wholeFee 0 0 ≤ scale := by decide +kernel
#print axioms wholeTable
#print axioms wholeInitial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
