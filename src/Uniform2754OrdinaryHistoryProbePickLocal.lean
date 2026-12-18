import Uniform2754OrdinaryHistoryProbePickActive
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

open Paired
variable {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
  (r : H → Choice) (b : H → Run) (y : Named D E G r b)

def both (e : E → Wide.Ticket) (g : G → Wide.Ticket) : Wide.Bids H :=
  (writeAt (front r b y).2 e,writeAt (back r b y) g)

def atOwner (o : Wide.Bids H) (j : H) : PairBid := (o.1 j,o.2 j)

theorem localClip (e : E → Wide.Ticket) (g : G → Wide.Ticket) (j : H) :
    atOwner (clip r b y (atOwner (both r b y e g) j)) j = atOwner (both r b y e g) j := by
  apply Prod.ext
  · by_cases h : j ∈ unspent r b y
    · simp [atOwner,clip,h]
    have a : j ∉ univ.image (front r b y).2 := by
      intro z
      obtain ⟨i,_,rfl⟩ := mem_image.mp z
      exact h (unspentEarly r b y i)
    simp [atOwner,clip,h,both,remote _ _ _ a]
  by_cases h : j ∈ eligibleLate b
  · simp [atOwner,clip,h]
  have a : j ∉ univ.image (back r b y) := by
    intro z
    obtain ⟨i,_,rfl⟩ := mem_image.mp z
    exact h (acceptsLate r b y i)
  simp [atOwner,clip,h,both,remote _ _ _ a]

theorem clipBox {X : Type} (p : X → Path) (L : H → Finset X) (w : Path)
    (e : E → Wide.Ticket) (g : G → Wide.Ticket) (j : H) :
    Wide.pairBox p L w (clip r b y (atOwner (both r b y e g) j)) j =
      Wide.pairBox p L w (both r b y e g) j := by
  have h := localClip r b y e g j
  obtain ⟨a,c⟩ := Prod.mk.inj h
  unfold Wide.pairBox
  rw [a,c]

#print axioms clipBox
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
