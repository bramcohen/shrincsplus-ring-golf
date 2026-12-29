import Uniform2752ReaderForgetRows
import Uniform2752ReaderHistogramInstall

/-! Both laws from one placement. For the installed law, only the
projection of a leaf onto the old exterior is used. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755.Primary.RootGame.Alias29.External.Projection (Starts)
open Short2755.Primary.RootGame.Counter92 (uniform)
open Uniform2752.Reader.Cells Uniform2752.Reader.Prep
open Alias29.U2754.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000
open BranchDraw
open Short2755.Primary.RootGame.Alias29.External.Projection (SF)

variable (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (book : Bank.book ⊆ D) [DecidableEq (ReaderSample D)] [DecidableEq (Exterior (Residue D))]
    {K Z : Type} [DecidableEq K] [Fintype Z]
    (key : Z → K) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)
    (expose : Z → Exterior (Residue D))
    {I : Type} [Fintype I] [Nonempty I]
    (L : I × (Fin (2^128) × Fin (2^128)) → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (loc : ∀ i j, L (i,j) → Z)
    (r : ∀ z, Replica (SF (dec z)))
    (v : ∀ t, Replica (BranchDraw.law (histogram L loc key) eligible dec t))

theorem source_install (baseAt : ∀ i j, L (i,j) → ReaderBase D)
    (source : Places L baseAt (readerBaseDraw s adv D))
    (reads : ∀ i j c, expose (loc i j c) =
      forgetRows D (fresh_cover book) (readerKey j.1 j.2) (baseAt i j c)) :
    let leaf := histogram L loc key
    let pop := Population leaf eligible dec L r v
    let obs := observation leaf eligible dec L loc r v
    Places pop (fun i j c => baseAt i j c.1.1) (readerBaseDraw s adv D) ∧
      ∀ j : Fin (2^128) × Fin (2^128), ∀ t : ReaderSample D,
        Pr[= t | installBase D σ sites (readerKey j.1 j.2) <$> readerBaseDraw s adv D] =
          ENNReal.ofReal (massAt pop (fun i k c =>
            branchOutput D σ sites book leaf eligible dec expose (obs i k c)) j t : ℝ) := by
  constructor
  · exact augment_places (Augmented L r) v (fun i j c => baseAt i j c.1)
      (augment_places L r baseAt source)
  · refine histogram_install s adv D σ sites book key eligible dec expose L loc r v ?_ ?_
    · intro e
      simp only [reads]
      exact forget_sample s adv D (fresh_cover book) L baseAt source e
    · intro i j c
      rw [reads]
      rfl

end
end Uniform2752.Machine.Completion
