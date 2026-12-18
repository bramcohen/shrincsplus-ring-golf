import RootFundPad
namespace Short2755.Primary.RootGame.CellChoice.Build
open Windows Coverage Credit Shared RateAudit Grid.Join.CoverageSplit Finset FitsCert
open Grid.Join.CoverageSplit.RootInactive (both pooled)
open Grid.Join.CoverageSplit.RootInput.Offer (Frozen)
open _root_.Short2755.Primary.Grid.Join.Measure
open AllRows Trio.Track.Both Trio.Track
open Alt131.Bucket Distinct ShrincsGolfCandidate.CodeW Placement.Decode
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (Adv)
open Counter92 (shared sharedCount sharedScan observe goodDigest goodGives Salt)
noncomputable section
set_option maxHeartbeats 14000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 10000

open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ind detGame detBad)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal


open scoped Classical
open ShrincsGolfCandidate.Bgs4.Ext2899.R97 (ev_const probEvent_eq_ev_ind ind_of ind_of_not)
def residualBudget : ℚ := 2/2^160/tier - (1/2^160 + 1/2^348)
theorem residualFloor : 999999/1000000/2^160 ≤ residualBudget := by decide +kernel

theorem routePad (q : ℕ) (low : 1 ≤ q) :
    Primary.allowance * padded q (allowanceAt q+1/2^160+1/2^348+residualBudget) ≤ q*(1/2^127) := by
  by_cases h : 100 ≤ q
  · rw [allowanceAt,if_pos h,← Prefix.loadCeiling q]
    unfold Prefix.loaded combined131 padded
    rw [if_pos h,if_pos h]
    apply mul_le_mul_of_nonneg_left _ (by decide +kernel)
    refine add_le_add ?_ le_rfl
    apply mul_le_mul_of_nonneg_left _ (by decide +kernel)
    have t : tier*(1/2^160+1/2^348+residualBudget)+1/2^160 ≤ 3/2^160 := by decide +kernel
    linarith only [t]
  · let r := Primary.allowance * (biasFactor * (tier*(99/100/2^127) + half131))
    have pos : 0 ≤ 1/2^127-r := by decide +kernel
    have c : Primary.allowance * padded 1 (99/100/2^127+1/2^160+1/2^348+residualBudget) ≤ 1/2^127 :=
      by decide +kernel
    have t : (1:ℚ) ≤ q := by exact_mod_cast low
    have e := mul_nonneg (sub_nonneg.mpr t) pos
    dsimp only [r] at e
    unfold allowanceAt padded
    rw [if_neg h,if_neg h,if_neg h]
    simp only [padded,show ¬ (100:ℕ) ≤ 1 by decide,if_false,Nat.cast_one] at c
    linarith only [c,e]
#print axioms routePad
end
end Short2755.Primary.RootGame.CellChoice.Build
