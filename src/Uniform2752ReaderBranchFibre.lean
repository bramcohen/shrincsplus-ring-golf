import Uniform2752ReaderFibreLaw
import Uniform2752ReaderBranchCount

/-! Count active tags and idle leaves by frequency and independent
replica indices. The population can be the completedReplica. -/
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
open _root_.Uniform2752.Machine (Replica)
open _root_.Uniform2752.Machine.Completion (independent counted fibre_law)

variable {K Z : Type} [Fintype Z] [DecidableEq K]
    (leaf : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)
    {p : ProbComp (Branches leaf eligible dec)} (pop : Replica p)

def activePath (b : (leaf.drawn eligible dec).B) (v : Starts × DigTab) :
    Branches leaf eligible dec := Sum.inl (b,v)

def idlePath (z : Z) (v : Starts × Rows) : Branches leaf eligible dec := Sum.inr (z,v)

theorem live_count
    (mass : ∀ b, counted pop (activePath leaf eligible dec b)
      (ENNReal.ofReal ((leaf.drawn eligible dec).w b : ℝ)))
    (prod : ∀ b, independent pop (activePath leaf eligible dec b)
      (Counter92.uniform Starts) (ST (dec b.val.1))) :
    LiveCount leaf eligible dec p := by
  intro b r H
  exact fibre_law pop (activePath leaf eligible dec b)
    (fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2) (mass b) (prod b) r H

theorem idle_count
    (mass : ∀ z, counted pop (idlePath leaf eligible dec z)
      (if ¬eligible (leaf.key z) then ENNReal.ofReal (leaf.p z : ℝ) else 0))
    (prod : ∀ z, independent pop (idlePath leaf eligible dec z)
      (Counter92.uniform Starts) (Counter92.uniform Rows)) :
    IdleCount leaf eligible dec p := by
  intro z r h
  have eq := fibre_law pop (idlePath leaf eligible dec z)
    (fun _ _ e => (Prod.mk.inj (Sum.inr.inj e)).2) (mass z) (prod z) r h
  exact eq.trans (by rw [ite_mul, zero_mul])

end
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
