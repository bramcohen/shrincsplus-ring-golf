import Uniform2752ReaderBranchLaw
import Uniform2752ReaderPhysicalAtom
import ReaderReplica2752

/-! Convert start/option counts on active tags and direct uniform
counts on idle leaves to the pre-exchange physical atom. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] tab frame msg
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Machine (atom_mean)

variable {B K Z : Type} [Fintype Z] [DecidableEq K] [DecidableEq B]
    (L : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)
    (read : Z → Starts → Rows → B)

abbrev Branches := ((L.drawn eligible dec).B × Starts × DigTab) ⊕ (Z × Starts × Rows)

def branchRead : Branches L eligible dec → B :=
  Sum.elim (fun v => read v.1.val.1 v.2.1 (combined v.1.val.2 v.2.2))
    (fun v => read v.1 v.2.1 v.2.2)

variable (p : ProbComp (Branches L eligible dec))

def LiveCount : Prop :=
  ∀ b r H, Pr[= Sum.inl (b,r,H) | p] =
    ENNReal.ofReal ((L.drawn eligible dec).w b : ℝ) *
      (Pr[= r | Counter92.uniform Starts] * Pr[= H | ST (dec b.val.1)])

def IdleCount : Prop :=
  ∀ z r h, Pr[= Sum.inr (z,r,h) | p] =
    if ¬eligible (L.key z) then ENNReal.ofReal (L.p z : ℝ) *
      (Pr[= r | Counter92.uniform Starts] * Pr[= h | Counter92.uniform Rows]) else 0

theorem branch_atom (live : LiveCount L eligible dec p) (idle : IdleCount L eligible dec p)
    (t : B) :
    Pr[= t | branchRead L eligible dec read <$> p] =
      activeAtom L eligible dec (fun _ => Counter92.uniform Starts) read t +
      idleAtom L eligible (fun _ => Counter92.uniform Starts) read t := by
  let f := fun (b : (L.drawn eligible dec).B) r H =>
    if read b.val.1 r (combined b.val.2 H) = t then (1 : ℝ≥0∞) else 0
  let g := fun z r h => if read z r h = t then (1 : ℝ≥0∞) else 0
  refine Eq.trans ?_ (_root_.Uniform2752.Reader.Branch.expectation p
    (fun b => ENNReal.ofReal ((L.drawn eligible dec).w b : ℝ))
    (fun z => ENNReal.ofReal (L.p z : ℝ)) (fun z => ¬eligible (L.key z))
    (fun _ => Counter92.uniform Starts) (fun _ => Counter92.uniform Starts)
    (fun b => ST (dec b.val.1)) (fun _ => Counter92.uniform Rows) live idle f g)
  rw [← atom_mean, expectedValue_map]
  apply congrArg (expectedValue p)
  funext v
  rcases v with ⟨b,r,H⟩ | ⟨z,r,h⟩
  · by_cases hit : read b.val.1 r (combined b.val.2 H) = t <;> simp [branchRead, f, hit]
  · by_cases hit : read z r h = t <;> simp [branchRead, g, hit]

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
