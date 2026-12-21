import Uniform2754IncompleteSideFlagRoot
import Uniform2754IncompleteSideGeometricKey
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
namespace FlagWeights
open _root_.Uniform2754.SideEval.Wide
set_option maxHeartbeats 700000
set_option maxRecDepth 24000

theorem fourCases :
    marks = {∅,{(true,true)},{(true,false)},{(true,true),(true,false)}} := by
  unfold marks
  decide

def fourApply (v : ℕ → ℚ) (flip : Bool) (f : Flags → ℚ) (a : Flags) :=
  v 0 * extend f a ∅ +
  v 1 * extend f a {(true,!flip)} +
  v 2 * extend f a {(true,flip)} +
  v 3 * extend f a {(true,true),(true,false)}

def eightApply (v : ℕ → ℚ) (flip : Bool) (f : Flags → ℚ) (a : Flags) :=
  fourApply v flip f a +
    if (false,flip) ∈ a then 0 else
      fourApply (fun k => v (k+4)) flip f (insert (false,flip) a)

variable {s : Four.Spec} {gap gap' : ℕ}

theorem fourEval (z y : ℕ) (flip : Bool) (f : Flags → ℚ) (a : Flags) :
    evalAt marks (fraction z y 0 flip) f a =
      fourApply (fun i => (digit 128 (y*4+i) z:ℚ)/2^76) flip f a := by
  rw [evalAt,fourCases,sum_insert (by decide),sum_insert (by decide),
    sum_insert (by decide),sum_singleton]
  cases flip <;> simp [fraction,idx,fourApply] <;> ring

theorem combinedEq (R : s.Run gap) (y : ℕ) (flip : Bool) (f : Flags → ℚ) (a : Flags) :
    combined R y flip f a =
      eightApply (fun k => (R.part y k:ℚ)/2^76) flip f a := by
  unfold combined boundaryValue eightApply
  rw [fourEval,fourEval]
  simp only [fourApply, Four.Spec.Run.part, Four.Spec.Run.pick,
    Nat.reduceAdd, Nat.reduceMod, Nat.reduceLT, if_true, if_false]

theorem balancedScore (u v : ℕ → ℚ) :
    eightApply u false (eightApply v true Geometric.finish) ∅ =
      u 0*v 0 + u 0*v 6 + u 1*v 4 + u 4*v 1 + u 4*v 7 +
        u 5*v 5 + u 6*v 0 + u 6*v 6 + u 7*v 4 := by
  simp [eightApply,fourApply,extend,Geometric.finish,finishFee,balanced,
    Bool.forall_bool,Finset.disjoint_left,Finset.Nonempty]
  ring

theorem pairedScore (R : s.Run gap) (T : s.Run gap') (y : ℕ) :
    combined R y false (combined T (s.last-y) true Geometric.finish) ∅ =
      (R.chargeAt T y : ℚ) / 2^152 := by
  rw [combinedEq]
  have eq := funext (combinedEq T (s.last-y) true Geometric.finish)
  rw [eq,balancedScore,Four.Spec.Run.chargeAt]
  push_cast
  ring

#print axioms pairedScore
end FlagWeights
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
