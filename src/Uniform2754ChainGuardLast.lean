import Uniform2754ChainGuardSeeds
namespace Uniform2754.ChainGuard
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory Saturate
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 17000

theorem saturated {k : ℕ} (hk : 4 ≤ k) (L : List ℚ) (i : ℕ) :
    run (fun r => cell k r false) L i = 1 := by
  induction L generalizing i with
  | nil =>
    rw [run,Saturate.cell,if_neg (by decide),PhysicalRanks.firstCell,if_neg (by omega)]
  | cons c L ih => rw [run,ih,ih];ring

def terminal (q k : ℕ) : ℚ := (seed k (q-k):ℚ)/U

variable {H : Type} [Fintype H] [DecidableEq H]
theorem seedLast (hq : Fintype.card H ≤ 28) (g : H → Paired.Status) :
    tightPrice g false ≤ terminal (Fintype.card H) (ChainBins.count g) *
      d^((cohort g .fresh).card + (cohort g .older).card) := by
  have q : ChainBins.count g ≤ Fintype.card H := card_le_univ _
  by_cases hk : ChainBins.count g < 4
  · unfold terminal
    rw [←seedEq _ _ (by omega) hk]
    exact last g
  have h : seed (ChainBins.count g) (Fintype.card H - ChainBins.count g) = U := by
    generalize ChainBins.count g = k at hk ⊢
    unfold seed;split <;> first | rfl | omega
  rw [tightPrice,saturated (show 4 ≤ ChainBins.count g by omega),terminal,h,
    div_self (by unfold U;positivity),one_mul]
  exact one_le_pow₀ (by unfold d;norm_num)

theorem scalarLast {T : ℕ → ℕ → ℚ} (hq : Fintype.card H ≤ 28)
    (upper : ∀ k ≤ Fintype.card H, terminal (Fintype.card H) k ≤ T 11 k)
    (g : H → Paired.Status) :
    tightPrice g false ≤ T 11 (ChainBins.count g) *
      d^((cohort g .fresh).card + (cohort g .older).card) := by
  exact (seedLast hq g).trans (mul_le_mul_of_nonneg_right (upper _ (card_le_univ _))
    (by unfold d;positivity))

#print axioms scalarLast
end
end Uniform2754.ChainGuard
