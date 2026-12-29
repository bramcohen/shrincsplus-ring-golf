import Uniform2752ReaderSelectorMass
import Uniform2752ReaderAllRows

/-! ReaderMixture §3 before the shared tape. At one installed sample,
the active and inactive masses sum to the uniform physical row mass. -/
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

variable {B K Z : Type} [Fintype Z] [DecidableEq K] [DecidableEq B]
    (L : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)
    (starts : Z → ProbComp Starts) (read : Z → Starts → Rows → B) (t : B)

def leafAtom (z : Z) : ℝ≥0∞ :=
  ENNReal.ofReal (L.p z : ℝ) * expectedValue (starts z) (fun r =>
    expectedValue (Counter92.uniform Rows) (fun rows => if read z r rows = t then 1 else 0))

def activeAtom : ℝ≥0∞ :=
  let T := L.drawn eligible dec
  ∑ b : T.B, ENNReal.ofReal (T.w b : ℝ) * expectedValue (starts b.val.1) (fun r =>
    expectedValue (ST (dec b.val.1)) (fun H =>
      if read b.val.1 r (combined b.val.2 H) = t then 1 else 0))

def idleAtom : ℝ≥0∞ :=
  ∑ z ∈ univ.filter (fun z => ¬eligible (L.key z)), leafAtom L starts read t z

theorem physical_atom :
    activeAtom L eligible dec starts read t + idleAtom L eligible starts read t =
      ∑ z, leafAtom L starts read t z := by
  have h := all_rows (L.drawn eligible dec) eligible (fun b => b.val.1) (fun b => b.val.2)
    dec (L.selector_mass eligible dec) starts (q := 0)
    (fun z r rows _ _ => if read z r rows = t then 1 else 0)
  simp only [avg_const] at h
  exact h

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
