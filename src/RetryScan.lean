import RetryState
import RootCountScan
namespace Short2755.Primary.RootGame.RetryBudget
open Windows RateAudit FitsCert ShrincsGolfCandidate.CodeW CountCert
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.RootInput Placement.Decode
open Offer (Frozen)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000
attribute [local irreducible] Offer.pick Offer.failed Scan.gate acceptSplit hit loss rate
variable {F : Frozen} {a : Bad}

def prob (F : Frozen) (s : Offer.State) :=
  Loop.play (Offer.pick F) acceptSplit (Offer.failed F) s (received unitPay)

theorem lower (o : Ordinary F a) (n : ℕ) (s : Offer.State) (hs : clean a s)
    (k : ℕ) (hk : s.rej+k ≤ 26) : 1-loss n k ≤ prob F s n := by
  have base : ∀ t m, 0 ≤ prob F t m := fun t m =>
    (Loop.play_unit (Offer.pick F) acceptSplit (Offer.failed F) t m).1
  induction n generalizing k s with
  | zero =>
    apply le_trans _ (base _ _)
    unfold loss
    rw [pow_zero]
    exact sub_nonpos.mpr (le_add_of_nonneg_right (pow_nonneg (show 0 ≤ D by decide +kernel) _))
  | succ n ih =>
    cases k with
    | zero =>
      apply le_trans _ (base _ _)
      unfold loss
      rw [pow_zero]
      exact sub_nonpos.mpr (le_add_of_nonneg_left (pow_nonneg (show 0 ≤ R by decide +kernel) _))
    | succ k =>
      let u := 1-loss n (k+1)
      let v := 1-loss n k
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
      have b := step n k _ _ (rates a).1 (rates a).2.1
      dsimp [u,v] at t
      linarith only [t,b]

theorem ordinaryFailure (o : Ordinary F a) :
    1-CountCert.play F unitPay (2^26) ≤ 1/2^389 := by
  apply le_trans _ perRequest
  exact sub_le_comm.mp (lower o _ {} (clean_empty a) 26 (by decide))
#print axioms ordinaryFailure
end
end Short2755.Primary.RootGame.RetryBudget
