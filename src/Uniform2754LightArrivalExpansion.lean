import Uniform2754ChainRadiusProofJointShiftArrPoly
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! UNTESTED. Expand each group of identical slots by the number selected
and the number of early arrivals. A late arrival has degree q+1. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate
open Contacts Paths Finset Polynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace ArrivalExpansion

structure SlotGroup where
  count : ℕ
  early : ℕ
  late : ℕ

def factor (q : ℕ) (g : SlotGroup) : Polynomial ℕ :=
  (1 + C g.early * Polynomial.X + C g.late * Polynomial.X^(q+1))^g.count

def expandGroup (q : ℕ) (g : SlotGroup) (tail : ℕ → ℕ) (r : ℕ) : ℕ :=
  ∑ n ∈ range (g.count+1), ∑ e ∈ range (n+1),
    let l := n-e
    let shift := e+(q+1)*l
    g.count.choose n * n.choose e * g.early^e * g.late^l *
      (if shift ≤ r then tail (r-shift) else 0)

theorem factor_coeff (q : ℕ) (g : SlotGroup) (P : Polynomial ℕ) (r : ℕ) :
    (factor q g * P).coeff r = expandGroup q g P.coeff r := by
  unfold factor expandGroup
  rw [add_assoc, add_comm 1, add_pow, sum_mul, finsetSum_coeff]
  refine sum_congr rfl fun n _ => ?_
  rw [one_pow, mul_one, add_pow, sum_mul, sum_mul, finsetSum_coeff]
  refine sum_congr rfl fun e _ => ?_
  let l := n-e
  have term :
      ((C g.early * Polynomial.X : Polynomial ℕ)^e * (C g.late * Polynomial.X^(q+1))^l *
        (n.choose e : Polynomial ℕ)) * (g.count.choose n : Polynomial ℕ) * P =
      C (g.count.choose n * n.choose e * g.early^e * g.late^l) *
        (P * Polynomial.X^(e+(q+1)*l)) := by
    rw [mul_pow, mul_pow, ← pow_mul, pow_add Polynomial.X e ((q+1)*l)]
    have hC : ∀ m : ℕ, (Polynomial.C m : Polynomial ℕ) = (m : Polynomial ℕ) :=
      fun m => Polynomial.C_eq_natCast m
    simp only [map_mul, map_pow, hC]
    ring
  rw [term, coeff_C_mul, coeff_mul_X_pow']

def series (q : ℕ) : List SlotGroup → Polynomial ℕ
  | [] => 1
  | g :: gs => factor q g * series q gs

def expansion (q : ℕ) : List SlotGroup → ℕ → ℕ
  | [] => fun r => if r = 0 then 1 else 0
  | g :: gs => expandGroup q g (expansion q gs)

theorem series_coeff (q : ℕ) (gs : List SlotGroup) :
    (series q gs).coeff = expansion q gs := by
  induction gs with
  | nil => funext r; simp [series, expansion, coeff_one, eq_comm]
  | cons g gs ih =>
    funext r
    rw [series, factor_coeff, ih, expansion]

/-- A single slot either stays empty, shifts by one early arrival, or
shifts by one late arrival. The guards rule out truncated subtraction. -/
def transfer (q a b : ℕ) (v : ℕ → ℕ) (r : ℕ) : ℕ :=
  v r + a * (if 1 ≤ r then v (r-1) else 0) +
    b * (if q+1 ≤ r then v (r-(q+1)) else 0)

theorem transfer_mono (q a b : ℕ) {v w : ℕ → ℕ} (h : ∀ r, v r ≤ w r) (r : ℕ) :
    transfer q a b v r ≤ transfer q a b w r := by
  unfold transfer
  refine Nat.add_le_add (Nat.add_le_add (h r) (Nat.mul_le_mul_left _ ?_))
    (Nat.mul_le_mul_left _ ?_)
  · split <;> first | exact h _ | exact le_rfl
  · split <;> first | exact h _ | exact le_rfl

private theorem shifted_coeff (P : Polynomial ℕ) (a d r : ℕ) :
    (P * (C a * Polynomial.X^d)).coeff r =
      a * (if d ≤ r then P.coeff (r-d) else 0) := by
  rw [mul_left_comm, coeff_C_mul, coeff_mul_X_pow']

theorem slot_coeff (P : Polynomial ℕ) (q a b r : ℕ) :
    (P * (1 + C a * Polynomial.X + C b * Polynomial.X^(q+1))).coeff r =
      transfer q a b P.coeff r := by
  have early := shifted_coeff P a 1 r
  rw [pow_one] at early
  rw [mul_add, mul_add, mul_one, coeff_add, coeff_add, early, shifted_coeff, transfer]

theorem expansion_succ (q a b m : ℕ) (gs : List SlotGroup) (r : ℕ) :
    expansion q (⟨m+1,a,b⟩ :: gs) r =
      transfer q a b (expansion q (⟨m,a,b⟩ :: gs)) r := by
  rw [← series_coeff, ← series_coeff, series, series]
  let A : Polynomial ℕ := 1 + C a * Polynomial.X + C b * Polynomial.X^(q+1)
  change (A^(m+1) * series q gs).coeff r =
    transfer q a b (A^m * series q gs).coeff r
  rw [pow_succ, mul_right_comm]
  exact slot_coeff (A^m * series q gs) q a b r

#print axioms transfer_mono
#print axioms slot_coeff
#print axioms expansion_succ

def slots (w : Window) (u b age tag count : ℕ) : List SlotGroup :=
  let part := fun c k => SlotGroup.mk k (rateUnit u b false age (trim w age c))
    (rateUnit u b true age (trim w age c))
  let used := min tag count
  let top := if tag = 2 then 1 else 0
  [part 1 (count-used), part 2 (used-top), part 4 top]

def groups (w : Window) (u b q : ℕ) : List SlotGroup :=
  slots w u b 2 (erased w).ty w.y ++ slots w u b 3 (erased w).tz w.z ++
    [⟨q-w.k-w.x-w.y-w.z, num u b, num u b⟩]

theorem arrival_expansion (w : Window) (u b q : ℕ) :
    (arrivalPoly w u b q).coeff = expansion q (groups w u b q) := by
  rw [← series_coeff]
  have h : arrivalPoly w u b q = series q (groups w u b q) := by
    simp only [arrivalPoly, blockProduct, palette, erased, groups, slots,
      List.cons_append, List.nil_append, series, factor, one_pow, one_mul, mul_one, mul_assoc]
  rw [h]

end ArrivalExpansion
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.RefinedGate

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
open Paired Paired.Duty.RefinedGate
open Paired.Duty.RefinedGate.ArrivalExpansion

theorem incomingWord_expansion (u b q : ℕ) (w : Window) (r : ℕ) :
    incomingWord u b q w r = expansion q (groups w u b q) r := by
  rw [incomingWord, arrivalRead, arrival_expansion]

#print axioms incomingWord_expansion
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse
