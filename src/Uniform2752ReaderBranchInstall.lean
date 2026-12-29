import Uniform2752ReaderBranchCount
import Uniform2752ReaderConcreteRows
import Uniform2754ImagesDomain

/-! The installed marginal from the two source branch counts. The
readout depends on the branch, the starts and the newly sampled rows.
No additional test of the installed sample probabilities is needed. -/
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

theorem fresh_cover {D : Finset Query} (book : Bank.book ⊆ D) (sk : SecretKey) (i : Index) :
    location sk i ∈ D := by
  apply book
  apply Bank.included
  rcases i with m | ⟨m,r⟩ <;> rfl

private theorem map_atom {I J A B : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [DecidableEq B] (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (x : ∀ i j, L (i,j) → A) (f : A → B) (t : B) :
    Pr[= t | f <$> jointSample L x] =
      Pr[= t | jointSample L (fun i j c => f (x i j c))] := by
  rw [← atom_mean, ← atom_mean]
  simp only [jointSample, sampleAt, expectedValue_map, expectedValue_bind]

variable (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (book : Bank.book ⊆ D) [DecidableEq (ReaderSample D)] [DecidableEq (Exterior (Residue D))]
    {K Z : Type} [DecidableEq K] [Fintype Z]
    (leaf : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)
    (expose : Z → Exterior (Residue D))
    {I : Type} [Fintype I] [Nonempty I]
    (L : I × (Fin (2^128) × Fin (2^128)) → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (branch : ∀ i j, L (i,j) → Branches leaf eligible dec)

def branchOutput :=
  branchRead leaf eligible dec (fun z => concreteRows D σ sites (fresh_cover book) (expose z))

theorem branch_installed
    (rep : (residual leaf expose).Represents (exteriorDraw s adv (Residue D)))
    (live : LiveCount leaf eligible dec (jointSample L branch))
    (idle : IdleCount leaf eligible dec (jointSample L branch))
    (key : ∀ i j c, (branchOutput D σ sites book leaf eligible dec expose (branch i j c)).1 =
      readerKey j.1 j.2)
    (j : Fin (2^128) × Fin (2^128)) (t : ReaderSample D) :
    Pr[= t | installBase D σ sites (readerKey j.1 j.2) <$> readerBaseDraw s adv D] =
      ENNReal.ofReal (massAt L (fun i k c =>
        branchOutput D σ sites book leaf eligible dec expose (branch i k c)) j t : ℝ) := by
  refine residual_installed s adv D σ sites (Residue D) (physicalSplit D (fresh_cover book))
    leaf eligible dec expose L _ rep key ?_ j t
  intro u
  let f := branchOutput D σ sites book leaf eligible dec expose
  have eq := branch_atom leaf eligible dec
    (fun z => concreteRows D σ sites (fresh_cover book) (expose z)) (jointSample L branch) live idle u
  exact eq.symm.trans ((map_atom L branch f u).trans (joint_atom_law L _ u))

end
end Uniform2752.Machine.Completion
