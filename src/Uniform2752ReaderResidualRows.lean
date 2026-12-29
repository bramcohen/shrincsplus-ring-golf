import Uniform2752ReaderPhysicalAtom
import ReaderReplica2752

/-! Average the residual exterior independently of starts and message
rows. The representation condition does not expose either fresh table. -/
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

variable {B K Z E : Type} [Fintype Z] [DecidableEq K] [DecidableEq B] [DecidableEq E]
    (L : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)
    (expose : Z → E) (p : ProbComp E) (read : E → Starts → Rows → B)

def residual : Leaves E Z := ⟨L.p,L.p_nn,expose⟩

def redrawRows : ProbComp B :=
  p >>= fun e => Counter92.uniform Starts >>= fun r => read e r <$> Counter92.uniform Rows

theorem residual_atom (rep : (residual L expose).Represents p) (t : B) :
    Pr[= t | redrawRows p read] =
      activeAtom L eligible dec (fun _ => Counter92.uniform Starts) (fun z => read (expose z)) t +
      idleAtom L eligible (fun _ => Counter92.uniform Starts) (fun z => read (expose z)) t := by
  rw [physical_atom]
  let G := fun e => expectedValue (Counter92.uniform Starts) (fun r =>
    expectedValue (Counter92.uniform Rows) (fun rows =>
      if read e r rows = t then (1 : ℝ≥0∞) else 0))
  refine Eq.trans ?_ ((residual L expose).ev_eq rep G)
  rw [← _root_.Uniform2752.Machine.atom_mean, redrawRows, expectedValue_bind]
  apply congrArg (expectedValue p)
  funext e
  simp only [G, expectedValue_bind, expectedValue_map, apply_ite, Rat.cast_zero, Rat.cast_one, ENNReal.ofReal_zero, ENNReal.ofReal_one]

theorem uniform_split {X Y W : Type} [Fintype X] [Fintype Y] [Fintype W]
    [Nonempty X] [Nonempty Y] [Nonempty W] (e : X ≃ Y × W) (f : X → ℝ≥0∞) :
    expectedValue (Counter92.uniform X) f =
      expectedValue (Counter92.uniform Y) (fun y =>
        expectedValue (Counter92.uniform W) (fun w => f (e.symm (y,w)))) := by
  simp only [expectedValue_def, tsum_fintype, Counter92.uniform,
    @probOutput_uniformSample X (SampleableType.ofFintype X),
    @probOutput_uniformSample Y (SampleableType.ofFintype Y),
    @probOutput_uniformSample W (SampleableType.ofFintype W),
    Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul, mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv e _ _ ?_
  intro x
  simp only [Prod.mk.eta, Equiv.symm_apply_apply, ← mul_assoc]
  rw [ENNReal.mul_inv (by simp) (by simp)]

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
