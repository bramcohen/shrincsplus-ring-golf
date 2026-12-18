import Uniform2754OutsideTripleInteriorFutureDigits
import Uniform2754OutsideTripleInteriorFutureBill
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000

/-- Only the depth-dependent upper caps are required. -/
def chainFee (n : ℕ) (α : ℕ → ℚ) (d b p : ℕ) :=
  ∑ j ∈ range (n-d+1), if 4 ≤ d+j then
    (pathCount j b p:ℚ) * ∏ i ∈ range j, α (d+i) else 0

variable {n : ℕ} {α : ℕ → ℚ}

theorem chainStep (hn : n ≤ 28) (pos : ∀ i, 0 ≤ α i) {d b : ℕ}
    (hd : d<n) (hb : b<62) (p : ℕ) :
    (∑ e ∈ wholeCandidates b p, chainFee n α (d+1) (wholeJump e) (b+1) * ((mult e:ℚ) * α d))
      ≤ chainFee n α d b p := by
  unfold chainFee
  simp_rw [sum_mul]
  rw [sum_comm,show n-d+1 = (n-(d+1)+1)+1 by omega,sum_range_succ' _ (n-(d+1)+1)]
  simp only [pathZero,if_neg (show ¬62 ≤ b by omega),Nat.cast_zero,zero_mul,ite_self,add_zero]
  apply sum_le_sum
  intro j hj
  have lim := mem_range.mp hj
  rw [show d+(j+1)=d+1+j by omega,prod_range_succ' _ j]
  by_cases z : 4 ≤ d+1+j
  · have align : (∏ i ∈ range j, α (d+(i+1))) = ∏ i ∈ range j, α (d+1+i) := by
      apply prod_congr rfl
      intro i _
      rw [show d+(i+1)=d+1+i by omega]
    simp only [if_pos z]
    rw [align,add_zero]
    have h : (∑ e ∈ wholeCandidates b p, (mult e:ℚ) * pathCount j (wholeJump e) (b+1)) ≤
        pathCount (j+1) b p := by exact_mod_cast pathStep hb (show j<28 by omega) p
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h
      (mul_nonneg (prod_nonneg fun i (_ : i ∈ range j) => pos (d+1+i)) (pos d)))
    rw [sum_mul]
    apply sum_le_sum
    intro e _
    exact le_of_eq (by ring)
  simp [z]

def chainTable (hn : n ≤ 28) (pos : ∀ i, 0 ≤ α i) :
    InteriorTable n (fun d e => (mult e:ℚ) * α d) where
  price := chainFee n α
  nn := by
    intro d b p
    exact sum_nonneg (fun _ _ => ite_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (prod_nonneg fun _ _ => pos _)) le_rfl)
  close := by
    intro d b p hd hl hb
    unfold chainFee
    apply le_trans _ (single_le_sum (fun j _ => ite_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (prod_nonneg fun _ _ => pos _)) le_rfl) (mem_range.mpr (show 0<n-d+1 by omega)))
    simp [pathZero,hb,hl]
  step := fun _ _ p hd hb _ => chainStep hn pos hd hb p

#print axioms chainTable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
