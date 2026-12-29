import Uniform2752ReaderReplicaBase
import Uniform2752ReaderStatusStart

/-! Keep the common status outside both successive product draws.
The entire old fibre and every fresh choice stay inside. -/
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

namespace Initial
variable (s : Submission) (adv : Adversary s.sizes) (D : Finset Query)
    (σ : SecretKey → BitVec 128) (sites : ∀ sk a, request (σ sk) a ∈ D)
    (book : Bank.book ⊆ D) [DecidableEq (ReaderSample D)] [DecidableEq (Exterior (Residue D))]
    (u : Replica (readerBaseDraw s adv D))
    {T : Type} [Fintype T] [DecidableEq T] (status : u.I → T)
    {Z : Type} [Fintype Z] (e : Point s adv D u ≃ Z)
    {K : Type} [DecidableEq K] (key : Z → K)
    (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)

def location (i : u.I) (j : Pair) (c : ByStatus u status (i,j)) : Z := e (c.val,j)

def grouped := histogram (ByStatus u status) (location s adv D u status e) key

variable (r : ∀ z, Replica (SF (dec z)))
    (v : ∀ t, Replica (BranchDraw.law (grouped s adv D u status e key) eligible dec t))

theorem status_install :
    let old := ByStatus (J := Pair) u status
    let l := grouped s adv D u status e key
    let pop := Population l eligible dec old r v
    let obs := observation l eligible dec old (location s adv D u status e) r v
    Places pop (fun _ _ c => u.out c.1.1.val) (readerBaseDraw s adv D) ∧
      ∀ j : Pair, ∀ t : ReaderSample D,
        Pr[= t | installBase D σ sites (readerKey j.1 j.2) <$> readerBaseDraw s adv D] =
          ENNReal.ofReal (massAt pop (fun i k c =>
            branchOutput D σ sites book l eligible dec (expose s adv D book u e) (obs i k c)) j t : ℝ) :=
  source_install s adv D σ sites book key eligible dec (expose s adv D book u e)
    (ByStatus u status) (location s adv D u status e) r v (fun _ _ c => u.out c.val)
    (byStatus_places (J := Pair) u status) (by
      intro i j c
      simp only [expose, location, Equiv.symm_apply_apply])

omit [DecidableEq (ReaderSample D)] [DecidableEq (Exterior (Residue D))] [Fintype T] in
theorem status_fixed (keep : T → Prop)
    (fixed : ∀ j w, eligible (key (e (w,j))) ↔ keep (status w))
    (i : u.I) (j : Pair)
    (c : Population (grouped s adv D u status e key) eligible dec (ByStatus u status) r v (i,j)) :
    eligible (key (location s adv D u status e i j c.1.1)) ↔ keep (status i) := by
  unfold location
  rw [fixed, c.1.1.property]

end Initial
end
end Uniform2752.Machine.Completion
