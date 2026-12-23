import Alias29ColumnFinal
import Alias29ColumnClassify
import Alias29ColumnTabs

/-! UNTESTED. The decoder witnesses for the `law` hypothesis of `Local.assess`: for the strong game `(strongKey u f h).model.game` the decoder is
`Projection.classify` of its mask and carry, and for `Wide.game a u` it is `Projection.wideClassify u.t a`. Both are the existing `Projection.law` and
`Projection.wideLaw`, read through `accDist (config g)`, so no new law is needed for these two games; the decoder depends only on the key and the failure
data, not on the length or the row. -/
namespace Short2755.Primary.RootGame.Alias29.External
open Windows RateAudit Finset
open Counter92 (Salt)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 850000
set_option maxRecDepth 200000
set_option exponentiation.threshold 10000
open _root_.Alias29.Digest Batch
open Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix Distinct
open CellChoice.Build CellChoice.Build.KeyTail

/-- UNTESTED. A decoder for the strong game, from `Projection.law`. -/
theorem strong_accDist (u : Key) (f : Failures) (h : strong f) :
    ∃ dec : BitVec 256 → Option Answer,
      𝒮[_root_.Alias29.TableRun.accDist (config (strongKey u f h).model.game)] = 𝒮[Projection.decodeLaw dec] := by
  have e : _root_.Alias29.TableRun.accDist (config (strongKey u f h).model.game) =
      Projection.drawIf (pass (strongKey u f h).m u.t) (dist (strongKey u f h).m u.t) := by
    unfold _root_.Alias29.TableRun.accDist Projection.drawIf
    simp only [config, Counter92.params, Model.game, Key.model, map_eq_bind_pure_comp]
    try rfl
  refine ⟨Projection.classify (strongKey u f h).m u.t, ?_⟩
  rw [e]
  exact Projection.law _ _

/-- UNTESTED. A decoder for the wide game, from `Projection.wideLaw`. -/
theorem wide_accDist (u : Key) (a : Wide.SetData) :
    ∃ dec : BitVec 256 → Option Answer,
      𝒮[_root_.Alias29.TableRun.accDist (config (Wide.game a u))] = 𝒮[Projection.decodeLaw dec] := by
  have e : _root_.Alias29.TableRun.accDist (config (Wide.game a u)) =
      Projection.drawIf (Wide.pass a u.t) (Wide.dist a u.t) := by
    unfold _root_.Alias29.TableRun.accDist Projection.drawIf
    simp only [config, Counter92.params, Wide.game, map_eq_bind_pure_comp]
    try rfl
  refine ⟨Projection.wideClassify u.t a, ?_⟩
  rw [e]
  exact Projection.wideLaw _ _

#print axioms strong_accDist
#print axioms wide_accDist
end
end Short2755.Primary.RootGame.Alias29.External
