import Uniform2754IncompleteSeedRepair
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

theorem ways_add (d e n : ℕ) :
    ways (d+e) n = ∑ j ∈ range (n+1), ways d j * ways e (n-j) := by
  rw [waysEq8 n _ _ le_rfl,pow_add,Polynomial.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j hj
  rw [waysEq8 n d j (by have := mem_range.mp hj;omega),waysEq8 n e (n-j) (Nat.sub_le _ _)]

def conv (d : ℕ) (F : ℕ → ℚ) (n : ℕ) :=
  ∑ j ∈ range (n+1), (ways d j : ℚ) * F (n-j)

theorem conv_add (d e : ℕ) (F : ℕ → ℚ) (n : ℕ) :
    conv (d+e) F n = conv d (conv e F) n := by
  unfold conv
  simp only [ways_add,Nat.cast_sum,Nat.cast_mul,sum_mul,mul_sum]
  rw [sum_sigma' (σ:=fun _ : ℕ => ℕ),sum_sigma' (σ:=fun _ : ℕ => ℕ)]
  refine sum_bij' (fun a _ => ⟨a.2,a.1-a.2⟩) (fun a _ => ⟨a.1+a.2,a.1⟩) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_sigma,mem_range] at ha ⊢
    omega
  · intro a ha
    simp only [mem_sigma,mem_range] at ha ⊢
    omega
  · intro a ha
    simp only [mem_sigma,mem_range] at ha
    apply Sigma.ext
    · dsimp; omega
    · rfl
  · intro a ha
    apply Sigma.ext
    · rfl
    · simp
  · intro a ha
    simp only [mem_sigma,mem_range] at ha
    dsimp
    rw [show n-a.2-(a.1-a.2)=n-a.1 by omega,mul_assoc]

#print axioms conv_add
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
