import Uniform2752ReaderResidualDraw

/-! The pre-exchange installed law for both_marginals, from the
residual leaf representation and the two tape-free branch counts. -/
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
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (R : Type) [Fintype R] [Nonempty R]

open Alias29.U2754.Digest (Answer)
open Uniform2752.Reader.Prep
open ShrincsGolfCandidate.CodeW
variable [DecidableEq (ReaderSample D)] [DecidableEq (Exterior R)]
    (splitTable : SecretKey → RawTable → (↥D → BitVec 256) ≃ R × Starts × Rows)
    {K Z : Type} [DecidableEq K] [Fintype Z]
    (leaf : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)
    (expose : Z → Exterior R)

def physicalMass (t : ReaderSample D) : ℝ≥0∞ :=
  let read := fun x => putRows D σ sites R splitTable (expose x)
  activeAtom leaf eligible dec (fun _ => uniform Starts) read t +
    idleAtom leaf eligible (fun _ => uniform Starts) read t

theorem residual_law (rep : (residual leaf expose).Represents (exteriorDraw s adv R))
    (t : ReaderSample D) :
    Pr[= t | readerDraw s adv D σ sites] =
      physicalMass D σ sites R splitTable leaf eligible dec expose t := by
  refine Eq.trans ?_ (residual_atom leaf eligible dec expose (exteriorDraw s adv R)
    (putRows D σ sites R splitTable) rep t)
  rw [← atom_mean, ← atom_mean, exterior_draw s adv D σ sites R splitTable]

variable {I : Type} [Fintype I] [Nonempty I]
    (L : I × (Fin (2^128) × Fin (2^128)) → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (z : ∀ i j, L (i,j) → ReaderSample D)

theorem residual_installed (rep : (residual leaf expose).Represents (exteriorDraw s adv R))
    (key : ∀ i j c, (z i j c).1 = readerKey j.1 j.2)
    (counted : ∀ t, physicalMass D σ sites R splitTable leaf eligible dec expose t =
      ENNReal.ofReal (umean (Fin (2^128) × Fin (2^128)) (fun j => massAt L z j t) : ℝ))
    (j : Fin (2^128) × Fin (2^128)) (t : ReaderSample D) :
    Pr[= t | installBase D σ sites (readerKey j.1 j.2) <$> readerBaseDraw s adv D] =
      ENNReal.ofReal (massAt L z j t : ℝ) :=
  installed_atoms s adv D σ sites L z key
    (fun u => (residual_law s adv D σ sites R splitTable leaf eligible dec expose rep u).trans
      (counted u)) j t

end
end Uniform2752.Machine.Completion
