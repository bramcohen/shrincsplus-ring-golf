import Uniform2754HighSourceOrderedEventOrdPinSingle

/-! Keep multiplicities of the unmarked requests. Their subtrees must
continue. A marked copy has already consumed its own pin, so its two
children can both be absent. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
open Finset RunChain
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
namespace RequestForest
open ForestJoint ForestMass PinFlow

structure RequestRow where
  marks : Slice
  hidden : Site → ℕ

variable (R : ℕ → Slice) (b : ℕ → ℚ) (P : Finset Pin) (E : Field)
local notation "L" => labels R b P E 46
local notation "branchAt" => branch R P E L

/-- The root forest starts at the current date. The requested copies
are additional factors. All factors split the future pins by disjoint
union convolution. -/
def remainder (t : ℕ) (w : RequestRow) : PinFlow Pin :=
  forestProduct R P E L (46-t) t *
    (∏ x ∈ w.marks, branchAt t x) *
    ∏ x : Site, PinFlow.through (t,x) (branchAt t x) ^ w.hidden x

def localWeight (t : ℕ) (w : RequestRow) : ℝ :=
  (∏ x ∈ w.marks, E (t-1) x * PinFlow.marked b P t x) *
    ∏ x : Site, E (t-1) x ^ w.hidden x

def pending (t : ℕ) (w : RequestRow) : ℝ :=
  localWeight b P E t w * (remainder R b P E t w).coeff (latePins t P)

private theorem prod_empty_coeff {ι : Type} [DecidableEq ι] (s : Finset ι) (f : ι → PinFlow Pin) :
    (∏ i ∈ s, f i).coeff ∅ = ∏ i ∈ s, (f i).coeff ∅ := by
  induction s using Finset.induction_on with
  | empty => simp [one_coeff]
  | @insert i s hi ih => rw [prod_insert hi,prod_insert hi,mul_coeff_empty,ih]

private theorem pow_empty_coeff (f : PinFlow Pin) (k : ℕ) :
    (f ^ k).coeff ∅ = (f.coeff ∅) ^ k := by
  induction k with
  | zero => simp [one_coeff]
  | succ k ih => rw [pow_succ,pow_succ,mul_coeff_empty,ih]

theorem end_coeff (t : ℕ) (w : RequestRow) :
    (remainder R b P E t w).coeff ∅ = ∏ x : Site, (0 : ℝ) ^ w.hidden x := by
  unfold remainder
  generalize L = v
  simp [forestProduct, mul_coeff_empty, prod_empty_coeff, pow_empty_coeff,
    branch_unit, PinFlow.through]

theorem terminal (w : RequestRow) (hp : ∀ p ∈ P, p.1 ≤ 45) :
    pending R b P E 45 w =
      if w.hidden = (fun _ => 0) then ∏ x ∈ w.marks, E 44 x * PinFlow.marked b P 45 x else 0 := by
  have h : latePins 45 P = ∅ := filter_eq_empty_iff.mpr fun p h => not_lt.mpr (hp p h)
  rw [pending,h,end_coeff]
  split
  next h0 => simp [localWeight,h0]
  next hne =>
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
    have hzero : (∏ x : Site, (0 : ℝ) ^ w.hidden x) = 0 :=
      prod_eq_zero (mem_univ x) (zero_pow hx)
    rw [hzero,mul_zero]

#print axioms terminal
end RequestForest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl
