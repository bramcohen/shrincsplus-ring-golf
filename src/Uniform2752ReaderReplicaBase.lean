import Uniform2752ReaderSourceInstall

/-! An explicit starting placement for the two marginal laws.
The original replica index belongs to the leaf. It stays inside the local completion space so free words
can vary during the exchange. Thus its old base is
available even after adding selector and branch coordinates. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open Alias29.Contest Alias29.U2754.Images
open Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755.Primary.RootGame.Alias29.External.Projection (SF)
open Uniform2752.Reader.Cells Uniform2752.Reader.Prep
open Alias29.U2754.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000
set_option synthInstance.maxSize 35000
set_option exponentiation.threshold 10000

open ShrincsGolfCandidate.CodeW BranchDraw

theorem trivial_places {A J : Type} {p : ProbComp A} (u : Replica p) :
    Places (fun _ : Unit × J => u.I) (fun _ _ c => u.out c) p := by
  intro j f nn
  simp only [umean_const]
  exact u.mean f nn

namespace Initial
abbrev Pair := Fin (2^128) × Fin (2^128)

variable (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (book : Bank.book ⊆ D) [DecidableEq (ReaderSample D)] [DecidableEq (Exterior (Residue D))]
    (u : Replica (readerBaseDraw s adv D))

abbrev Point := u.I × Pair
abbrev Local := fun _ : Unit × Pair => u.I

variable {Z : Type} [Fintype Z] (e : Point s adv D u ≃ Z)

def loc (_ : Unit) (j : Pair) (i : u.I) : Z := e (i,j)

def expose (z : Z) : Exterior (Residue D) :=
  let x := e.symm z
  forgetRows D (fresh_cover book) (readerKey x.2.1 x.2.2) (u.out x.1)

variable {K : Type} [DecidableEq K] (key : Z → K)
    (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)

def leaf := histogram (Local s adv D u) (loc s adv D u e) key

variable (r : ∀ z, Replica (SF (dec z)))
    (v : ∀ t, Replica (BranchDraw.law (leaf s adv D u e key) eligible dec t))

theorem two_laws :
    let old := Local s adv D u
    let l := leaf s adv D u e key
    let pop := Population l eligible dec old r v
    let obs := observation l eligible dec old (loc s adv D u e) r v
    Places pop (fun _ _ c => u.out c.1.1) (readerBaseDraw s adv D) ∧
      ∀ j : Pair, ∀ t : ReaderSample D,
        Pr[= t | installBase D σ sites (readerKey j.1 j.2) <$> readerBaseDraw s adv D] =
          ENNReal.ofReal (massAt pop (fun i k c =>
            branchOutput D σ sites book l eligible dec (expose s adv D book u e) (obs i k c)) j t : ℝ) :=
  source_install s adv D σ sites book key eligible dec (expose s adv D book u e)
    (Local s adv D u) (loc s adv D u e) r v (fun _ _ c => u.out c)
    (trivial_places (J := Pair) u) (by
      intro i j c
      simp only [expose, loc, Equiv.symm_apply_apply])

end Initial
end
end Uniform2752.Machine.Completion
