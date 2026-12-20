import Uniform2754CarrierFourthRoute

/-! Apply the one-variable projection after summing the physical
transition tables. Its coefficients are nonnegative on nonnegative inputs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset Polynomial Moments _root_.Uniform2754.CarrierThird
noncomputable section
set_option maxHeartbeats 1600000

theorem two_nonneg (p : Census) (y : ℕ) : 0 ≤ (two p 0).coeff y := by
  rw [← source_eval,map_zero,eval_eq_sum_range,sum_range_succ']
  simp only [pow_succ,mul_zero,sum_const_zero,pow_zero,mul_one,zero_add]
  exact moments_pos p.a p.b p.c p.d 0 y

theorem output_coeff (Z : Finset Census) (T : Table) (y : ℕ) :
    (output Z T).coeff y = ∑ p ∈ Z, T p * (two p 0).coeff y := by
  simp only [output,finsetSum_coeff,coeff_C_mul]

theorem output_sum {α : Type*} (Z : Finset Census) (I : Finset α) (T : α → Table) (y : ℕ) :
    (output Z (fun p => ∑ i ∈ I, T i p)).coeff y =
      ∑ i ∈ I, (output Z (T i)).coeff y := by
  simp only [output_coeff,sum_mul]
  rw [sum_comm]

theorem output_list {α : Type*} (Z : Finset Census) (xs : List α) (T : α → Table) (y : ℕ) :
    (output Z (fun p => (xs.map fun i => T i p).sum)).coeff y =
      (xs.map fun i => (output Z (T i)).coeff y).sum := by
  induction xs with
  | nil => simp [output_coeff]
  | cons x xs ih =>
    simp only [output_coeff,List.map_cons,List.sum_cons,add_mul,sum_add_distrib] at ih ⊢
    rw [ih]

def blockTable (T : Table) (w : Block) (lo hi u : ℕ) : Table :=
  fun z => ∑ h ∈ range (w.k+u-w.survivors+1),
    blockImage (states w.survivors h lo hi) T w z

theorem output_block (T : Table) (w : Block) (lo hi u a b y : ℕ) :
    (output (states w.k u a b) (blockTable T w lo hi u)).coeff y =
      (through T w lo hi u a b).coeff y := by
  rw [through,finsetSum_coeff]
  exact output_sum _ _ (fun h => blockImage (states w.survivors h lo hi) T w) _

#print axioms output_block
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
