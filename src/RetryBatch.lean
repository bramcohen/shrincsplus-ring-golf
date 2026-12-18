import AllRows
import RetryScan
namespace Short2755.Primary.RootGame.AllRows
open Windows RateAudit FitsCert Distinct ShrincsGolfCandidate.CodeW Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
set_option exponentiation.threshold 5000

theorem many (p : ℚ) (n : ℕ) (hp : 0 ≤ p) (h : 1-p ≤ 1/2^389) (hn : n ≤ 2^41) :
    1-1/2^348 ≤ p^n := by
  have b := one_add_mul_le_pow (show -2 ≤ p-1 by linarith only [hp]) n
  rw [show 1+(p-1) = p by ring] at b
  have t : (n : ℚ) ≤ 2^41 := by exact_mod_cast hn
  have c := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℚ) n)
  linarith only [t,c,b]

theorem batchFailure {K : Type} [Fintype K] (ν : Law K) (bad : K → Bad)
    (F : K → Frozen) (o : ∀ k, Ordinary (F k) (bad k)) (w : Row) (hw : w ∈ tightTable) :
    1-(prior ν (Draws w)).ev (event F w) ≤ 1/2^348 := by
  have hn : 2^40+w.cap ≤ 2^41 := by
    have h : ∀ r ∈ tightTable, 2^40+r.cap ≤ 2^41 := by decide +kernel
    exact h w hw
  rw [mass ν bad F o,CountCert.probability]
  apply sub_le_comm.mpr
  rw [←RootGame.const (layout ν bad).ν (1-1/2^348)]
  apply RootGame.mono
  intro k
  exact many _ _ (CountCert.play_unit (F k) (2^26)).1 (RetryBudget.ordinaryFailure (o k)) hn

#print axioms batchFailure
end
end Short2755.Primary.RootGame.AllRows
