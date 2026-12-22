import Alias29ColumnFinal

/-! UNTESTED. `Charged` and `Comparison` are monotone downwards in the amount. -/
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail
variable {Msg : Type} [Fintype Msg] [DecidableEq Msg]
variable {K : Type} (f : K → Failures) (u : K → Key)
    (adv : K → Adv Salt Msg Answer) (q n : ℕ)

/-- UNTESTED. A comparison for a larger amount gives the comparison for any smaller amount, with the same auxiliary data. -/
theorem Stopped.comparison_mono {D : Type} (g : Game D) (a : Adv Salt Msg D) (L : ℕ) (w : Row) {x y : ℝ≥0∞}
    (h : y ≤ x) (c : Stopped.Comparison g a q L w x) : Stopped.Comparison g a q L w y :=
  ⟨c.aux, c.small, h.trans c.cover, c.fixed⟩

/-- UNTESTED. `Charged` is monotone downwards in its amount: the amount in `Screen.traces` may be lowered to anything provable, which is how the gap and the
exceptional term are chosen. -/
theorem Charged.mono {k : K} {x y : ℝ≥0∞} (h : y ≤ x) (p : Charged f u adv q n k x) : Charged f u adv q n k y where
  bounded := h.trans p.bounded
  main hs m hm w := Stopped.comparison_mono q _ _ _ _ (tsub_le_tsub_right h _) (p.main hs m hm w)
  rare ns hu m hm w := Stopped.comparison_mono q _ _ _ _ (tsub_le_tsub_right h _) (p.rare ns hu m hm w)

#print axioms Stopped.comparison_mono
#print axioms Charged.mono
end
end Short2755.Primary.RootGame.Alias29.External
