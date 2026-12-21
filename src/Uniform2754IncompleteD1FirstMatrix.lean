import Uniform2754IncompleteD1FirstMass
import Uniform2754IncompleteD1MassPass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.SideEval.Wide.Thinning (startUnit field firstOutput firstMass mass)
set_option Elab.async false

def matrixEval (q n : ℕ) (s : ℕ → ℕ → State) (x : ℕ → ℕ → ℕ) (f : State → ℚ) :=
  (∑ i ∈ range n, ∑ j ∈ range (q+1),
    (mass q (x i) j : ℚ) * f (s i j)) / q.factorial

def firstFields (r : Row) (k j : ℕ) :=
  if k < j then 0 else
  if k = 0 then 0 else
  if j = k then k.factorial * ceilDiv (startUnit r.lanes r.width k) (2^k)
  else field 704 r.lanes (firstOutput r.lanes r.width) k j

def firstMatrix (r : Row) := matrixEval r.lanes (r.lanes+1) (firstTarget r) (firstFields r)

theorem firstFieldsEq (r : Row) {k : ℕ} (hk : k ≤ r.lanes) (j : ℕ) (hj : j ≤ k) :
    mass r.lanes (firstFields r k) j = firstPaid r k j := by
  rw [mass,firstFields,if_neg (by omega : ¬ k < j),firstPaid]
  split
  · rw [mul_zero]
  split
  · rename_i h
    subst j
    rw [←mul_assoc,Nat.div_mul_cancel (Nat.factorial_dvd_factorial hk)]
  rfl

theorem firstMatrixLe (r : Row) (f : State → ℚ) (nn : ∀ s, 0 ≤ f s) :
    firstEval r f ≤ firstMatrix r f := by
  unfold firstEval firstMatrix matrixEval
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro k hk
  have le := Nat.le_of_lt_succ (mem_range.mp hk)
  refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ le))
    (fun j _ _ => mul_nonneg (Nat.cast_nonneg _) (nn _)))
  apply sum_congr rfl
  intro j hj
  rw [firstFieldsEq r le j (Nat.le_of_lt_succ (mem_range.mp hj))]

def passAfterFirst (r : Row) (hq : r.lanes ≤ 28)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64) (last : 0 < r.last)
    (rest : ℕ → (State → ℚ) → ℚ)
    (start : ∀ f, (∀ s, 0 ≤ f s) → firstMatrix r f ≤ rest 1 f)
    (progress : ∀ t, 0 < t → t ≤ r.last → ∀ f, (∀ s, 0 ≤ f s) →
      rest t (step rankPrice r t f) ≤ rest (t+1) f) : MassPass rankPrice r where
  width := by omega
  eval t f := if t = 0 then value f (initial r) else rest t f
  start _ _ := le_refl _
  advance := by
    intro t ht f nn
    cases t with
    | zero => exact (firstPass hq hu last f nn).trans ((firstMatrixLe r f nn).trans (start f nn))
    | succ t => exact progress (t+1) (by omega) ht f nn

#print axioms passAfterFirst
#print axioms firstMatrixLe
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
