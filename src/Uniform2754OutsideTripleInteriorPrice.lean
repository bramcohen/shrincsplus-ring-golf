import Uniform2754OutsideTripleInteriorDigits
import Uniform2754OutsideTripleInteriorCell
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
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
    (∑ e ∈ wholeCandidates b p, chainFee n α (d+1) (wholeJump e) (b+1) * α d)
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
    rw [←sum_mul,←sum_mul,align,add_zero]
    have h : (∑ e ∈ wholeCandidates b p, (pathCount j (wholeJump e) (b+1):ℚ)) ≤
        pathCount (j+1) b p := by exact_mod_cast pathStep hb (show j<28 by omega) p
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right h
      (mul_nonneg (prod_nonneg fun i (_ : i ∈ range j) => pos (d+1+i)) (pos d))
  simp [z]

def chainTable (hn : n ≤ 28) (pos : ∀ i, 0 ≤ α i) :
    InteriorTable n (fun d _ => α d) where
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

/-- Extension multiplier, normalized to the sum of three equal ordered quotes.
The caps on the first three choices are left symbolic and need not equal q/2048. -/
def extraFactor (n : ℕ) (α : ℕ → ℚ) :=
  (∑ j ∈ range (n-3+1), if 1 ≤ j then
      (pathCount (j+3) 0 0:ℚ) * ∏ i ∈ range j, α (3+i) else 0) / 3

theorem factorFee (hn : 3 ≤ n) (α : ℕ → ℚ) :
    chainFee n α 0 0 0 = extraFactor n α * (3 * (α 0 * α 1 * α 2)) := by
  unfold chainFee extraFactor
  simp only [Nat.sub_zero,zero_add]
  rw [show n+1 = (n-3+1)+1+1+1 by omega,sum_range_succ',sum_range_succ',sum_range_succ']
  simp only [show ¬4 ≤ 0 by decide,show ¬4 ≤ 1 by decide,show ¬4 ≤ 2 by decide,
    if_false,add_zero]
  rw [show ∀ x : ℚ, x / 3 * (3 * (α 0 * α 1 * α 2)) = x * (α 0 * α 1 * α 2)
    by intro x;ring,sum_mul]
  apply sum_congr rfl
  intro j _
  simp only [show j+1+1+1 = j+3 by omega,show (4 ≤ j+3) ↔ (1 ≤ j) by omega]
  split
  · rw [show j+3=3+j by omega,prod_range_add,prod_range_succ,prod_range_succ,
        prod_range_succ,range_zero,prod_empty]
    rw [add_comm 3 j]
    ring
  simp

#print axioms factorFee
#print axioms chainTable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
