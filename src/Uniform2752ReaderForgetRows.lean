import Uniform2752ReaderConcreteRows

/-! Forget the fresh coordinates of an old base placement. This gives
the exterior law on which new selector and start draws depend. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins Starts TS)
open Short2755.Primary.RootGame.Counter92 (uniform redraw)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 16000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000

variable (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (cover : ∀ sk i, Uniform2752.Reader.Cells.location sk i ∈ D)

open ShrincsGolfCandidate.Bgs4.Ext2899.R97

def forgetRows (sk : SecretKey) (b : ReaderBase D) : Exterior (Residue D) :=
  (sk, b.1, b.2.2, (physicalSplit D cover sk b.1 b.2.1).1)

theorem forget_draw (f : Exterior (Residue D) → ℝ≥0∞) :
    expectedValue (exteriorDraw s adv (Residue D)) f =
      expectedValue (uniform (Fin (2^128) × Fin (2^128))) (fun j =>
        expectedValue (readerBaseDraw s adv D) (fun b =>
          f (forgetRows D cover (readerKey j.1 j.2) b))) := by
  rw [exteriorDraw, expectedValue_bind, expectedValue_def, expectedValue_def,
    tsum_fintype, tsum_fintype]
  symm
  refine Fintype.sum_equiv readerKeyEquiv _ _ ?_
  intro j
  simp only [uniform, probOutput_uniformSample, Fintype.card_congr readerKeyEquiv]
  refine congrArg (fun x : ℝ≥0∞ => (Fintype.card SecretKey : ℝ≥0∞)⁻¹ * x) ?_
  simp only [readerBaseDraw, installedDraw, redraw, expectedValue_bind, expectedValue_pure]
  apply congrArg (expectedValue _)
  funext layout
  apply congrArg (expectedValue _)
  funext raw
  rw [swap_draw]
  apply congrArg (expectedValue _)
  funext coins
  rw [uniform_split (physicalSplit D cover (readerKey j.1 j.2) raw.val)]
  simp only [forgetRows, Equiv.apply_symm_apply, ev_const]
  rfl

variable {I : Type} [Fintype I] [Nonempty I]
    (L : I × (Fin (2^128) × Fin (2^128)) → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (baseAt : ∀ i j, L (i,j) → ReaderBase D)

theorem forget_sample [DecidableEq (Exterior (Residue D))]
    (source : Places L baseAt (readerBaseDraw s adv D))
    (t : Exterior (Residue D)) :
    Pr[= t | exteriorDraw s adv (Residue D)] =
      Pr[= t | jointSample L (fun i j c =>
        forgetRows D cover (readerKey j.1 j.2) (baseAt i j c))] := by
  rw [← atom_mean, ← atom_mean, forget_draw s adv D cover, jointSample, expectedValue_bind]
  apply congrArg (expectedValue _)
  funext j
  let f := fun e : Exterior (Residue D) => if e = t then (1 : ℚ) else 0
  have nn (e) : 0 ≤ f e := by unfold f; split <;> simp
  exact (source j (fun b => f (forgetRows D cover (readerKey j.1 j.2) b))
    (fun _ => nn _)).trans ((sampleAt_mean L (fun i k c =>
      forgetRows D cover (readerKey k.1 k.2) (baseAt i k c)) j f nn).symm)

end
end Uniform2752.Machine.Completion
