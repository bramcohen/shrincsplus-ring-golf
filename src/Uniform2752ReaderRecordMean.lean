import Uniform2752ReaderReconstruct

/-! Evaluate arbitrary key and mask statistics on the joint law. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.RowsPremise
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail
open _root_.Uniform2752.Reuse.Mask
open _root_.Alias29.U2754.Images (RawTable)
open ShrincsGolf (Query SecretKey)
open OracleComp OracleComp.EvalDist Finset
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000

variable {D : Finset Query}
    {Ut : RawTable → SecretKey → UpperRow (layoutDeep D).top (upperHiTop (layoutDeep D))}
    {Us : RawTable → SecretKey → UpperRow (layoutDeep D).suffix (upperHiSuffix (layoutDeep D))}
    {Ub : RawTable → SecretKey → UpperRow (layoutDeep D).branch (upperHiBranch (layoutDeep D))}
    {Uo : RawTable → SecretKey → OwnerRow (layoutDeep D)}
    (r : RowsPremise D Ut Us Ub Uo)

theorem record_mean
    (G : RawTable × Experiment.Seed D → Failures → ℝ≥0∞) :
    expectedValue (avgKeys nu (Experiment.original D)) (fun k =>
      G k (productFail (L2752 D) (W2752 Ut Us Ub Uo) k)) =
    expectedValue r.joint (fun z => G z.1 (r.reconstruct (r.keep z.2))) := by
  rw [← r.joint_fst, expectedValue_map, expectedValue_def, expectedValue_def]
  refine tsum_congr fun z => ?_
  by_cases h : z ∈ support r.joint
  · have eq : productFail (L2752 D) (W2752 Ut Us Ub Uo) z.1 =
        r.reconstruct (r.keep z.2) := r.supported z h
    simp only [Function.comp_apply, eq]
  · simp only [probOutput_eq_zero_of_not_mem_support h, zero_mul, mul_zero]

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.RowsPremise
