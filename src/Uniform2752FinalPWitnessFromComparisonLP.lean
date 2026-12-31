import Uniform2752FinalPLedgerP
import Uniform2752FinalPWitnessFromComparison
import Uniform2752FinalPAveraged
import Uniform2752FinalPWitnessFromRowLP
set_option autoImplicit false
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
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
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Final2754
open Final2754P.Interval
variable {Msg K C : Type} [Fintype Msg] [DecidableEq Msg] [Fintype C]
 (P : _root_.Alias29.U2754.DigestP.Point)
 (keys : ProbComp K) (fail : K → Failures) (coin : K → Law C)
 (v : K → C → Wide.Scan2754P.Input P) (adv : K → C → Adv Salt Msg Answer) (n : K → C → ℕ)
 (Q : ℕ) (amount gap : K → ℝ≥0∞) (actual : ℝ≥0∞)
theorem windowField_of_comparisonLP {H : ℕ} (hE : MeanCapEnds H) (hK : InScanH H P) {aL dL : ℚ}
  (Lg : External.LedgerP actualLaw largeLaw aL dL)
  (c : Comparison P fail coin v adv n Q amount gap) (hi : Q-2 ≤ 2^127) :
  ∀ k, strong (fail k) → 380688 ≤ Q-2 →
    ∃ (I J : Type) (_ : Fintype I) (_ : Fintype J) (p : ℚ), amount k - gap k ≤ ENNReal.ofReal (p:ℝ) ∧
      ∃ w : Draw2754P.Window P Whole I J (Q-2) p, Pinned w := by
 intro k hk large
 obtain ⟨z,hz,l,h⟩ : ∃ z ∈ tightTable, (z.lo ≤ Q-2 ∨ z = tightG) ∧ Q-2 ≤ z.hi := by
  by_cases short : Q-2 ≤ tightG.hi
  · exact ⟨tightG,by simp [tightTable],.inr rfl,short⟩
  obtain ⟨z,hz,l,h⟩ := tightCovered (Q-2)
   ((show 761376 ≤ tightG.hi by decide +kernel).trans (Nat.lt_of_not_ge short).le) hi
  exact ⟨z,hz,.inl l,h⟩
 obtain ⟨r,hr⟩ := AllRows.coverage z hz
 have m := c.main (2^40) (Or.inl rfl) z k hk
 refine ⟨_, C, inferInstance, inferInstance, _, ?_,
  rowWindowLP P (coin k) (fun j => postedMasked P (v k j) (fail k) hk) (adv k) (Q-2) z hE hK Lg hr large l hz h,
  rowWindow_pinnedLP P (coin k) (fun j => postedMasked P (v k j) (fail k) hk) (adv k) (Q-2) z hE hK Lg hr large l hz h⟩
 rw [splitBill_eq_mainCost]
 exact tsub_le_iff_right.mpr m
#print axioms windowField_of_comparisonLP
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
