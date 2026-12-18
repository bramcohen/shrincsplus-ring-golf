import Uniform2754OrdinaryHistoryProbePickReal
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

open Paired Wide.History2754.Witness
variable {D E G : Type} [Fintype D] [Fintype E] [Fintype G]
  (r : H → Choice) (b : H → Run) (y : Named D E G r b)

def firstOwners := univ.image (front r b y).1
def unspent := openOwners (Witness.block (firstOwners r b y) r) b

theorem unspentEarly (i : E) : (front r b y).2 i ∈ unspent r b y := by
  unfold unspent
  rw [blockFirst]
  refine mem_sdiff.mpr ⟨(y.1 (.inr i)).property,?_⟩
  intro h
  obtain ⟨j,_,e⟩ := mem_image.mp h
  have h' : y.1 (.inl j)=y.1 (.inr i) := Subtype.ext e
  cases y.1.injective h'

theorem acceptsLate (i : G) : back r b y i ∈ eligibleLate b :=
  (sideRange (commonSub r b) _).mpr ⟨y.2 i,rfl⟩

def clip (d : PairBid) : Wide.Bids H :=
  (fun j => if j ∈ unspent r b y then d.1 else none,
   fun j => if j ∈ eligibleLate b then d.2 else none)

theorem clipEarly (d : PairBid) (j : H) (t : Wide.Ticket)
    (e : (clip r b y d).1 j=some t) :
    Witness.block (firstOwners r b y) r j=.plain .dark ∧ b j=.dark := by
  by_cases h : j ∈ unspent r b y
  · exact (mem_filter.mp h).2
  simp [clip,h] at e

theorem clipLate (d : PairBid) (j : H) (t : Wide.Ticket)
    (e : (clip r b y d).2 j=some t) : b j=.dark := by
  by_cases h : j ∈ eligibleLate b
  · exact (mem_filter.mp h).2
  simp [clip,h] at e

#print axioms unspentEarly
#print axioms acceptsLate
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
