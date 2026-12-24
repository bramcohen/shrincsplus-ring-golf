import Uniform2754FinalScan
import Uniform2753R1RetryScript
set_option autoImplicit false
/-! The Lean `Wide.Scan2754.step` and the restated script (`Uniform2753R1RetryScript`):
* `step_from_arith`: the conclusion of `step` is `Uniform2753.R1Retry.step_arith` at
  `good = freq (data h)` and `miss = odds Search.bare - freq (lowerData h)`.
* `step_of_script`: if the script's `d`-th line holds (`Script.stepOK`) and the two Lean
  quantities equal the script's `good d` and `miss` (with `R = RetryBudget.R`, `tilt = tilt`), the
  conclusion of `step` follows without `advance`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
variable {f : Failures} (h : usable f)

theorem step_from_arith (n k : ℕ) :
    let a := 1-allowance n (k+1)
    let b := 1-allowance n k
    1-allowance (n+1) (k+1) ≤ a + (b-a)*(odds Search.bare - freq (lowerData h)) +
      (1-a)*freq (data h) := by
  have c := advance h
  have p : 0 ≤ odds Search.bare - freq (lowerData h) :=
    sub_nonneg.mpr (show freq (lowerData h) ≤ odds Search.bare from
      (freq_hi _).trans_eq barePrice.symm)
  have h1 : 1 - freq (data h) ≤ RetryBudget.R := by unfold RetryBudget.R; linarith [c.1]
  have := Uniform2753.R1Retry.step_arith RetryBudget.R tilt (freq (data h))
    (odds Search.bare - freq (lowerData h)) (by decide +kernel) (by decide +kernel) h1 c.2 p n k
  simpa only [allowance] using this

theorem step_of_script (S : Uniform2753.R1Retry.Script) (hs : S.stepOK) {d : ℕ} (hd : d ≤ S.top)
    (hR : S.R = RetryBudget.R) (ht : S.tilt = tilt)
    (hg : freq (data h) = S.good d) (hm : odds Search.bare - freq (lowerData h) = S.miss)
    (n k : ℕ) :
    let a := 1-allowance n (k+1)
    let b := 1-allowance n k
    1-allowance (n+1) (k+1) ≤ a + (b-a)*(odds Search.bare - freq (lowerData h)) +
      (1-a)*freq (data h) := by
  obtain ⟨m0, m1, m2, -, -⟩ := hs d hd
  have := Uniform2753.R1Retry.step_arith S.R S.tilt (S.good d) S.miss
    (by rw [hR]; decide +kernel) (by rw [ht]; decide +kernel) m2 m1 m0 n k
  rw [hR, ht] at this
  rw [hm, hg]
  simpa only [allowance] using this

#print axioms step_from_arith
#print axioms step_of_script
end
end Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754
