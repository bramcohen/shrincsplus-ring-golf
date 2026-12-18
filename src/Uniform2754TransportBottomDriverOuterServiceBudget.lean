import Uniform2754TransportBottomDriverOuterServiceMark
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
variable {sz : Sizes} {n : ℕ} (c : Common sz) (ss : Place → Spec sz) (U : Table) (d : Tape n)

variable (b : Table)
def paid (j : ℕ) := if hj : j < n then price c ss d b U ⟨j,hj⟩ else 0
theorem paid_le (j : ℕ) : paid c ss U d b j ≤ Probe.ceiling := by
  unfold paid
  split
  · unfold price Adaptive.price
    split
    · exact le_rfl
    exact Action.middlePair.ni
  exact Action.middlePair.ni
def stage (n j : ℕ) : Frame (Tape n) where
  alarm t := ∑ k ∈ range j, paid c ss U t b k
  surv t := alive c ss U t j
  interval t := intervalAt c ss U t j
def process (n : ℕ) (x : ℚ) (hx : Menu.c ≤ x) :
    Short2755.Primary.RootGame.Alias29.External.Stopped.History (fair n) x n where
  frame := stage c ss U b n
  initial := by
    simp only [stage,range_zero,sum_empty]
    exact RootGame.const _ _
  clean := by
    simp [stage,alive,flag,RootGame.const]
  step j hj := {
    g := fun t => paid c ss U t b j
    h := fun _ => Menu.m
    hidden := fun t => (paid_le c ss U t b j).trans Menu.exact_limits.2.2.1
    total := fun t => (add_le_add_left (paid_le c ss U t b j) Menu.m).trans
      (Menu.exact_limits.2.2.2.1.trans hx)
    guesses := by
      simp only [stage,sum_range_succ,RootGame.add,add_sub_cancel_left,le_refl]
    outputs := oneOutput c ss U ⟨j,hj⟩ }
theorem both (n : ℕ) (x : ℚ) (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    (fair n).ev (fun t => (∑ i, price c ss t b U i) + (1-alive c ss U t n)) ≤ cost x n := by
  apply (process c ss U b n x hx).pay lo hi
  intro t
  simp only [process,stage]
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [paid,dif_pos (Fin.isLt _),le_refl]
#print axioms both
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
