import Uniform2752ReaderRecordMean

/-! The exposed record suffices for both the usability test and
mask-dependent expectations. Retain the whole key in the statistic. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open _root_.Alias29.U2752 (images2752)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

variable {a : ShrincsGolf.Adversary images2752.sizes} {Q : ℕ} (r : Reader2752 a Q)

def Reader2752.fromRecord (b : r.rows.B) : Failures :=
  r.rows.reconstruct (r.rows.keep b)

theorem Reader2752.decision_supported (z) (hz : z ∈ support r.rows.joint) :
    r.decisionBit z.1 ↔ usable (r.fromRecord z.2) :=
  iff_of_eq (congrArg usable (r.rows.supported z hz))

theorem Reader2752.decision_exposed :
    ∃ g : r.rows.B₀ → Prop, ∀ z, r.decisionBit z ↔ g (r.rows.record z) :=
  ⟨fun b => usable (r.rows.reconstruct b),
    fun z => iff_of_eq (congrArg usable (r.rows.exact_mask z))⟩

theorem Reader2752.record_mean
    (G : RawTable × Experiment.Seed r.Dm → Failures → ℝ≥0∞) :
    expectedValue (avgKeys nu (Experiment.original r.Dm)) (fun k =>
      G k (productFail (L2752 r.Dm) (W2752rec r.keyRec r.Ut r.Us r.Ub r.Uo) k)) =
    expectedValue r.rows.joint (fun z => G z.1 (r.fromRecord z.2)) :=
  r.rows.record_mean G

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P
