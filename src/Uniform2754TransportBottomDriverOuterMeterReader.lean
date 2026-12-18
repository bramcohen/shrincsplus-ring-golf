import Uniform2754TransportBottomDriverOuterMeterEvaluation
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
open Channel
variable {sz : Sizes} (c : Common sz) (ss : Place → Spec sz) (U : Table)
    (Q : ℕ) (d : Tape (Q-2)) (f : Feed sz) (g : Game _root_.Alias29.Digest.Answer)
    (r : Starts) (H : DigTab) (z : Common sz) (tt : Place → Spec sz) (L : ℕ)
def alarm := signal g (endingAt c ss U d f (config g) r H L)
theorem nonnegative (b : Table) (i : Fin (Q-2)) : 0 ≤ price z tt d b U i := by
  unfold price Adaptive.price
  split
  · exact Action.middlePair.ni
  exact le_rfl
theorem premium_nn (tag : Table → Tape (Q-2) → Prop) : 0 ≤ premium z tt Q U d tag := by
  unfold premium flag
  split <;> decide
theorem bill_nn (tag : Table → Tape (Q-2) → Prop) (b : Table) : 0 ≤ bill z tt Q U d tag b :=
  add_nonneg (sum_nonneg (fun i _ => nonnegative U Q d z tt b i)) (premium_nn U Q d z tt tag)
theorem to_reader (route : Routed c ss U d f (config g) r H z tt) (safe : c.tree.Safe L)
    (tag : Table → Tape (Q-2) → Prop) (b : Table)
    (fires : tag U d → alarm c ss U Q d f g r H L) :
    ENNReal.ofReal (bill z tt Q U d tag b : ℝ) ≤
      Stopped.Reader.readout g (Meter.reward (gauge c ss U zeroLabel) c.tree d (channel c ss U d f))
        (endingAt c ss U d f (config g) r H L) := by
  rw [bill, Rat.cast_add, ENNReal.ofReal_add
    (Rat.cast_nonneg.mpr (sum_nonneg (fun i _ => nonnegative U Q d z tt b i)))
    (Rat.cast_nonneg.mpr (premium_nn U Q d z tt tag)),add_comm]
  unfold Stopped.Reader.readout
  dsimp only
  apply add_le_add
  · unfold premium flag
    split
    · rename_i e
      simp only [Rat.cast_one,ENNReal.ofReal_one]
      split
      · exact le_rfl
      rename_i h
      exfalso
      apply h
      rcases e with sig|mark
      · exact Or.inl (fires sig)
      right
      by_contra none
      apply mark
      unfold alive
      rw [flag,if_pos]
      intro i _ hi
      exact none ⟨i,(tick_mark c ss U d f (config g) r H z tt L route safe i).mpr hi⟩
    simp
  rw [Rat.cast_sum,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => Rat.cast_nonneg.mpr (nonnegative U Q d z tt b i))]
  exact sum_le_sum (fun i _ => tick_pay c ss U d f (config g) r H z tt L route safe b i)
#print axioms to_reader
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
