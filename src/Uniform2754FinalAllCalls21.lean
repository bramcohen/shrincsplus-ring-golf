import Uniform2754ImagesKeptLazy
namespace Alias29.U2754.Images.Kept
open ShrincsGolf Finset BigOperators
open scoped Classical
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 2500000
set_option exponentiation.threshold 1000
attribute [local irreducible] paid
set_option synthInstance.maxSize 35000

private theorem many {A : Type} [Fintype A] (cost : Message → A → ℕ) (cut : ℕ)
    (one : ∀ m, (𝔼 c, if cut < cost m c then (1:ℝ) else 0) ≤ 1/2^388) :
    (𝔼 c, if ∃ m, cut < cost m c then (1:ℝ) else 0) ≤ 1/2^132 := by
  let fee (m : Message) (c : A) : ℝ := if cut < cost m c then 1 else 0
  have nn (m : Message) (c : A) : 0 ≤ fee m c := by unfold fee; split <;> norm_num
  calc
    _ ≤ 𝔼 c, ∑ m, fee m c := by
      apply expect_le_expect
      intro c _
      split
      next h =>
        obtain ⟨m,hm⟩ := h
        have b := single_le_sum (s:=univ) (f:=fun m => fee m c) (fun m _ => nn m c) (mem_univ m)
        simpa only [fee,if_pos hm] using b
      exact sum_nonneg fun m _ => nn m c
    _ ≤ ∑ _ : Message, (1:ℝ)/2^388 := by
      rw [expect_sum_comm]
      exact sum_le_sum fun m _ => one m
    _ = _ := by
      have card : Fintype.card Message = 2^256 := Fintype.card_bitVec 256
      rw [sum_const,card_univ,card,nsmul_eq_mul]
      norm_num

def overLimit (z : Service) (sk : SecretKey) (c : Bank.Context) :=
  ∃ m, Alias29.Cycles.cutoff < paid (service z) sk m c

theorem allCalls (z : Service) (sk : SecretKey) (a : LocalMatches z sk) :
    (𝔼 c, if ∃ m, Alias29.Cycles.cutoff < paid (service z) sk m c then (1:ℝ) else 0) ≤ 1/2^132 := by
  exact many (paid (service z) sk) Alias29.Cycles.cutoff (fun m => (local_tail z sk m a).1)
#print axioms allCalls
end
end Alias29.U2754.Images.Kept
