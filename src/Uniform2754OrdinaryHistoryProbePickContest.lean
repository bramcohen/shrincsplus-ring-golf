import Uniform2754OrdinaryHistoryProbePickPrice
import Uniform2754OrdinaryNumeric
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

open Paired Wide.History2754.Witness Wide.History2754.Witness.Repeated
open Wide.History2754.Witness.Discount (Selection)

def rootTip (B : Terminal H) (S : Finset H) (a : Scored H) :=
  ∑ v ∈ available (Unit ⊕ a.D) S,B (some ((separate v).1 ()))
    (univ.image (separate v).2) (a.apply (separate v).2 (fun _ => 0))

theorem rootTipSum (B : Terminal H) (S : Finset H) (a : Scored H) :
    rootTip B S a =
      ∑ y ∈ S,groupedTip (B (some y)) (S.erase y) ∅ (fun _ => 0) a := by
  let F := fun t : (Σ _ : Unit ↪ H,a.D ↪ H) =>
    B (some (t.1 ())) (univ.image t.2) (a.apply t.2 (fun _ => 0))
  calc
    _ = ∑ v ∈ available (Unit ⊕ a.D) S,F (separate v) := rfl
    _ = ∑ t ∈ (available (Unit ⊕ a.D) S).image separate,F t := by rw [sum_image separateInj.injOn]
    _ = _ := by
      rw [slices,sum_sigma,pinSum]
      simp only [F,groupedTip,empty_union,rangePin,sdiff_singleton_eq_erase]
      all_goals rfl

def plainTip (B : Terminal H) (S : Finset H) (a : Scored H) :=
  ∑ v ∈ available a.D S,B none (univ.image v) (a.apply v (fun _ => 0))

def contest (q z : ℕ) (d : Fin 4) (r : H → Choice) (s : Selection)
    (near far : Scored H → ℚ) :=
  let D := ∑ j,withheld d (r j)
  scoreQuote s.first s.depth 254 (Ordinary2754.Second.need q z (28+d.val+1) 512 - D) near +
  scoreQuote s.first s.depth 254 (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-D) far

theorem contestPrice (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (s : Selection) (B : Terminal H) :
    numerical q z d r b s B =
      contest q z d r s (plainTip B (common r b)) (rootTip B (common r b)) := by
  unfold numerical contest
  dsimp only
  apply congrArg₂ (· + ·)
  · rw [orderedTree]
    apply congrArg (scoreQuote _ _ _ _)
    funext a
    simp only [groupedTip,plainTip,empty_union,common]
  rw [show rootTip B (common r b) = _ from funext (rootTipSum B (common r b)),linearQuote]
  simp_rw [orderedTree]
  all_goals rfl

#print axioms contestPrice
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
