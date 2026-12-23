import RetryScan
import RetryRatesGapStep
namespace Short2755.Primary.RootGame.RetryBudget
open Windows RateAudit FitsCert ShrincsGolfCandidate.CodeW CountCert
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
attribute [local irreducible] Offer.pick Offer.failed Scan.gate acceptSplit hit loss49 rate
variable {F : Frozen} {a : Bad}

/-! UNTESTED. `RetryScan.lower` for the sharper envelope `loss49`: the same play, state and remaining-rejection
invariants, with `step49` and the rate gap `rate_gap` in place of `step` and `rates`. -/

/-- UNTESTED. Lower bound on the success probability by the sharper envelope. -/
theorem lower49 (o : Ordinary F a) (n : ℕ) (s : Offer.State) (hs : clean a s)
    (k : ℕ) (hk : s.rej+k ≤ 26) : 1-loss49 n k ≤ prob F s n := by
  have base : ∀ t m, 0 ≤ prob F t m := fun t m =>
    (Loop.play_unit (Offer.pick F) acceptSplit (Offer.failed F) t m).1
  induction n generalizing k s with
  | zero =>
    apply le_trans _ (base _ _)
    unfold loss49
    rw [pow_zero]
    exact sub_nonpos.mpr (le_add_of_nonneg_right (pow_nonneg (show (0:ℚ) ≤ 1/49152 by norm_num) _))
  | succ n ih =>
    cases k with
    | zero =>
      apply le_trans _ (base _ _)
      unfold loss49
      rw [pow_zero]
      exact sub_nonpos.mpr (le_add_of_nonneg_left (pow_nonneg (show 0 ≤ R by decide +kernel) _))
    | succ k =>
      let u := 1-loss49 n (k+1)
      let v := 1-loss49 n k
      have pt : ∀ d, u + (v-u)*hit F d + (-v)*now F s unitPay d ≤
          Loop.rest (Offer.pick F) acceptSplit (Offer.failed F) s (received unitPay) n d := by
        intro d
        unfold Loop.rest now
        rcases miss F s d with ⟨e,b,c⟩|e
        · simp only [b,c,e,FitsCert.charge,mul_zero,add_zero]
          exact ih s hs _ hk
        · rw [e]
          cases Offer.pick F s d with
          | none =>
            simp only [FitsCert.charge,mul_zero,add_zero,mul_one,add_sub_cancel]
            have z := advance F s d
            exact ih _ (safe o hs d) k (by omega)
          | some r =>
            change u + (v-u)*1 + (-v)*1 ≤ 0
            linarith
      have t := umean_mono pt
      rw [umean_add,umean_add,umean_const,umean_mul_left,umean_mul_left,hitMass,attempt o hs (by omega)] at t
      unfold prob
      rw [Loop.split,now_eq,attempt o hs (by omega)]
      have b := step49 n k _ _ (rates a).1 (rate_gap a)
      dsimp [u,v] at t
      linarith only [t,b]

/-- UNTESTED. Ordinary per-request failure at fuel 2^25 is at most 1/2^395, from `lower49` at the empty state with
26 rejections left and `loss49_25`. -/
theorem ordinaryFailureShort (o : Ordinary F a) :
    1-CountCert.play F unitPay (2^25) ≤ 1/2^395 := by
  apply le_trans _ loss49_25
  exact sub_le_comm.mp (lower49 o _ {} (clean_empty a) 26 (by decide))

#print axioms lower49
#print axioms ordinaryFailureShort
end
end Short2755.Primary.RootGame.RetryBudget
