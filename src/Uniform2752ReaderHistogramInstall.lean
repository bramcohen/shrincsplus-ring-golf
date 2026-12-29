import Uniform2752ReaderDrawCounts
import Uniform2752ReaderLeafHistogram
import Uniform2752ReaderBranchInstall

/-! Derive the installed marginal for the extended population from
the exterior law before adding either fresh coordinate. -/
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

theorem histogram_install
    (ext : ∀ e, Pr[= e | exteriorDraw s adv (Residue D)] =
      Pr[= e | jointSample L (fun i j c => expose (loc i j c))])
    (aligned : ∀ i j c, (expose (loc i j c)).1 = readerKey j.1 j.2)
    (j : Fin (2^128) × Fin (2^128)) (t : ReaderSample D) :
    let leaf := histogram L loc key
    let pop := Population leaf eligible dec L r v
    let obs := observation leaf eligible dec L loc r v
    Pr[= t | installBase D σ sites (readerKey j.1 j.2) <$> readerBaseDraw s adv D] =
      ENNReal.ofReal (massAt pop (fun i k c =>
        branchOutput D σ sites book leaf eligible dec expose (obs i k c)) j t : ℝ) := by
  let leaf := histogram L loc key
  have h := counts leaf eligible dec L loc r v (histogram_freq L loc key)
  refine branch_installed s adv D σ sites book leaf eligible dec expose _
    (observation leaf eligible dec L loc r v)
    (histogram_rep L loc expose _ ext) h.1 h.2 ?_ j t
  intro i k c
  have hk (x : Branches leaf eligible dec) :
      (branchOutput D σ sites book leaf eligible dec expose x).1 =
        (expose (fromLeaf leaf eligible dec x)).1 := by cases x <;> rfl
  rw [hk, observation_leaf, aligned]

end
end Uniform2752.Machine.Completion
