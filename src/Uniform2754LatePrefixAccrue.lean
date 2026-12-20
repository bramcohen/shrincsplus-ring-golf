import Uniform2754LatePrefixRankTicket
import Uniform2754LatePrefixStep

/-! Pay for a rank block exactly once, on its last observed date.
Blocks beyond the horizon have probability at most one. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset Contacts RankMask
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000

def completed (j t : ℕ) : Finset (Fin 11) :=
  univ.filter fun b => 4*b.val ≤ j ∧ min (4*b.val+3) j < t

theorem completed_next {j t : ℕ} (le : t ≤ j) (b : Fin 11) (eq : b.val = t/4) :
    b ∉ completed j t ∧ completed j (t+1) =
      if t%4 = 3 ∨ t = j then insert b (completed j t) else completed j t := by
  constructor
  · simp only [completed,mem_filter,mem_univ,true_and]
    omega
  · ext i
    split <;> simp only [mem_insert,Fin.ext_iff,completed,mem_filter,mem_univ,true_and] <;> omega

variable {I : Type} [Fintype I] [DecidableEq I] (q : Tests I)

def piece (b : Fin 11) := price (digitTest b.val) (q.eligible b) (q.required b) (q.forbidden b)

theorem piece_bounds (b : Fin 11) : 0 ≤ piece q b ∧ piece q b ≤ 1 := by
  let _ : Nonempty (Fin (Paths.radix b.val)) := ⟨⟨0,(Paths.limits b.val).1⟩⟩
  rw [piece,price_eq]
  constructor
  · unfold avg
    exact div_nonneg (sum_nonneg fun z _ => probNN _) (Nat.cast_nonneg _)
  · refine le_trans ?_ (le_of_eq (avgConst (A:=Fin (Paths.radix b.val)) 1))
    apply avgMono
    intro z
    unfold probability
    refine le_trans ?_ (le_of_eq (avgConst (A:=I → Fin (Paths.radix b.val)) 1))
    apply avgMono
    intro y
    unfold Masks.ind
    split <;> norm_num

def accrued (j t : ℕ) := ∏ b ∈ completed j t, piece q b

omit [DecidableEq I] in
theorem accrued_zero (j : ℕ) : accrued q j 0 = 1 := by simp [accrued,completed]

theorem accrued_nn (j t : ℕ) : 0 ≤ accrued q j t :=
  prod_nonneg fun b _ => (piece_bounds q b).1

theorem accrued_final (j : ℕ) : q.cost ≤ accrued q j (j+1) := by
  let s := completed j (j+1)
  change (∏ b, piece q b) ≤ ∏ b ∈ s, piece q b
  rw [←prod_sdiff (subset_univ s)]
  exact mul_le_of_le_one_left (accrued_nn q _ _)
    (prod_le_one (fun b _ => (piece_bounds q b).1) (fun b _ => (piece_bounds q b).2))

theorem accrued_next (r : Row) {t : ℕ} (le : t ≤ r.last) (b : Fin 11) (eq : b.val = t/4)
    (fee : ℚ) (pay : closing r t = true → piece q b ≤ fee)
    (skip : closing r t = false → fee = 1) :
    accrued q r.last (t+1) ≤ accrued q r.last t * fee := by
  obtain ⟨out,next⟩ := completed_next le b eq
  unfold accrued
  rw [next]
  split
  · rename_i h
    rw [prod_insert out,mul_comm]
    exact mul_le_mul_of_nonneg_left (pay (by simpa [closing] using h)) (accrued_nn q _ _)
  · rename_i h
    rw [skip (by simp [closing]; tauto),mul_one]

#print axioms accrued_final
#print axioms accrued_next
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
