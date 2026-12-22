import Uniform2754LightWildPrefix
import Uniform2754LightStripDigits

/-! UNTESTED. Split off the clipped suffix of each strip. One wild
multiplication pays for the whole suffix, which vanishes at zero debt. -/
namespace Uniform2754.LightNumericBill
open Uniform2754.LightCost Uniform2754.LightPriceDigits

def bareCell (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b x : Nat) :=
  if b = 7 then bareLast q k x (d.first x)
  else barePrefix (fixedRate i b) (fixedRadix16 b) q k x
    (d.counts b x) (d.menu b) (d.lanes b)

private theorem suffixScale (f g : Nat → Nat) (m n r : Nat)
    (eq : ∀ j < n, f (m+j) = r * g (m+j)) :
    sumTo f (m+n) = sumTo f m + r * sumTo (fun j => g (m+j)) n := by
  induction n with
  | zero => simp [sumTo]
  | succ n ih =>
    rw [Nat.add_succ, sumTo, ih (fun j hj => eq j (by omega)),
      show sumTo (fun j => g (m+j)) (n+1) = sumTo (fun j => g (m+j)) n + g (m+n) by rfl,
      eq n (by omega), Nat.mul_add, Nat.add_assoc]

def clippedSum (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat) :=
  let n := q+1-k
  let m := min n (10-k)
  if 1 < b then
    sumTo (stripCell q i k d b) m +
      (if d.wild b = 0 then 0 else d.wild b *
        sumTo (fun j => bareCell q i k d b (m+j)) (n-m))
  else stripSum q i k d b

theorem clippedSum_eq (q : Nat) (i : Fin 3) (k : Nat) (d : StripInputs) (b : Nat)
    (zero : 1 < b → ∀ x, 9 < k+x → d.ordinary b x = fun _ _ _ _ _ => 0) :
    clippedSum q i k d b = stripSum q i k d b := by
  by_cases hb : 1 < b
  · let n := q+1-k
    let m := min n (10-k)
    have eq (j : Nat) (hj : j < n-m) :
        stripCell q i k d b (m+j) = d.wild b * bareCell q i k d b (m+j) := by
      have high : 9 < k+(m+j) := by unfold m at hj ⊢; omega
      simp only [stripCell, bareCell, zero hb _ high]
      split
      · exact prefixSum_wild _ _ _ _ _
      · exact splitPrefix_wild _ _ _ _ _ _ _ _ _
    have h := suffixScale (stripCell q i k d b) (bareCell q i k d b) m (n-m) (d.wild b) eq
    rw [show m+(n-m) = n by unfold m; omega] at h
    have guard (z : Nat) : (if d.wild b = 0 then 0 else d.wild b * z) = d.wild b * z := by
      by_cases hz : d.wild b = 0 <;> simp [hz]
    simp only [clippedSum, if_pos hb, guard]
    exact h.symm
  · simp only [clippedSum, if_neg hb]

#print axioms clippedSum_eq
end Uniform2754.LightNumericBill
