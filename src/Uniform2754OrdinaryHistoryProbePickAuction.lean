import Uniform2754OrdinaryHistoryProbePickContest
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


abbrev Claim (H : Type) :=
  Option H → Finset H → (H → ℕ) → Wide.History2754.Plan H → Gain H

def widen (y : Option H) (S : Finset H) := match y with
  | none => S
  | some i => insert i S

variable (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (m : Paired.Mask) (x : Row H 8) (s : Selection) (f : Claim H)

def auction : Terminal H := fun y S scores =>
  let U := widen y S
  ∑ e ∈ (retain7 q z r b m U d s.early s.fuel7 [0,1,2,3]).choices,
    e.2 * ∑ l ∈ (fine8 q z b x s.late s.fuel8).choices,l.2 * f y U scores e.1 l.1

def leftJob (a : Scored H) : Job a.D H := fun v =>
  f none (univ.image v) (a.apply v (fun _ => 0))

def rightJob (a : Scored H) : Job (Unit ⊕ a.D) H := fun v =>
  f (some ((separate v).1 ())) (univ.image v) (a.apply (separate v).2 (fun _ => 0))

theorem withRoot {D : Type} [Fintype D] (v : Unit ⊕ D ↪ H) :
    widen (some ((separate v).1 ())) (univ.image (separate v).2) = univ.image v := by
  have e : (separate v).1 = pin ((separate v).1 ()) :=
    Function.Embedding.ext fun i => by cases i;rfl
  conv_rhs => rw [imageParts,e,rangePin,singleton_union]
  rfl

def menuTotal {D : Type} [Fintype D] (job : Job D H) :=
  physicalMenus q z r b m d x s.early s.fuel7 s.late s.fuel8 [0,1,2,3] job

theorem auctionPrice :
    numerical q z d r b s (auction q z d r b m x s f) =
    contest q z d r s
      (fun a => menuTotal q z d r b m x s (leftJob f a))
      (fun a => menuTotal q z d r b m x s (rightJob f a)) := by
  rw [contestPrice]
  have e : rootTip (auction q z d r b m x s f) (common r b) =
      fun a => menuTotal q z d r b m x s (rightJob f a) := by
    funext a
    unfold rootTip auction menuTotal physicalMenus rightJob
    apply sum_congr rfl
    intro v _
    dsimp only
    rw [withRoot]
  rw [e]
  rfl

#print axioms auctionPrice
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
