import Uniform2754TransportBottomDriverOuterServiceBudget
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
theorem commuteEv {X Y : Type} [Fintype X] (μ : Law X) (S : Finset Y) (f : X → Y → ℚ) :
    μ.ev (fun i => ∑ y ∈ S, f i y) = ∑ y ∈ S, μ.ev (fun i => f i y) := by
  simp only [Law.ev,mul_sum]
  rw [sum_comm]
theorem recover {X : Type} (S : Finset X) (f g : X → ℚ)
    (h : (∑ i ∈ S, f i) / S.card ≤ (∑ i ∈ S, g i) / S.card) :
    (∑ i ∈ S, f i) ≤ ∑ i ∈ S, g i := by
  rcases S.eq_empty_or_nonempty with e | e
  · simp [e]
  exact (div_le_div_iff_of_pos_right (Nat.cast_pos.mpr (card_pos.mpr e) : (0:ℚ) < S.card)).mp h
def combined : ℚ := loss c ss d b U + (1-alive c ss U d n)
theorem joint_budget (R : Table) (k : Place → Prop) (n : ℕ) (x : ℚ)
    (hx : Menu.c ≤ x) (lo : floorQ ≤ x) (hi : x ≤ 1) :
    let S := accepted R c ss k
    (∑ U ∈ S, (fair n).ev (fun d => combined c ss U d b)) ≤ S.card * cost x n := by
  let S := accepted R c ss k
  dsimp only
  rw [←commuteEv]
  let f := fun (d : Tape n) (U : Table) => (∑ i, price c ss d b U i) + (1-alive c ss U d n)
  refine le_trans (b := (fair n).ev (fun d => ∑ U ∈ S, f d U)) (RootGame.mono _ ?_) ?_
  · intro t
    simp only [combined,f,sum_add_distrib]
    exact add_le_add_left (recover S (loss c ss t b) (fun U => ∑ i, price c ss t b U i)
      (charge R c ss t b k)) _
  rw [commuteEv]
  refine le_trans (sum_le_sum (g := fun _ => cost x n) (fun U _ => both c ss U b n x hx lo hi)) ?_
  rw [sum_const,nsmul_eq_mul]
#print axioms joint_budget
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
