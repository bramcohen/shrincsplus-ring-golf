import Uniform2754OrdinaryHistoryProbePickFixed
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
section
namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
variable {H : Type} [Fintype H] [DecidableEq H]

variable {n : ℕ} {A B : Chart} (u : A.D ↪ H) (t : B.D ↪ H) (labels : Fin n → H)
abbrev PairBid := Option Wide.Ticket × Option Wide.Ticket
abbrev Pick (A B : Chart) := (A.D → Wide.Ticket) × (B.D → Wide.Ticket)
def picks (A B : Chart) := Fintype.piFinset A.menu ×ˢ Fintype.piFinset B.menu
def projected (p : Pick A B) (k : Fin n) : PairBid :=
  (writeAt u p.1 (labels k),writeAt t p.2 (labels k))

theorem projectInj (early : ∀ i,∃ k,labels k=u i) (late : ∀ i,∃ k,labels k=t i) :
    Function.Injective (projected (A:=A) (B:=B) u t labels) := by
  intro p r h
  apply Prod.ext
  · funext i
    obtain ⟨k,e⟩ := early i
    have eq := congrArg Prod.fst (congrFun h k)
    simpa only [projected,e,own,Option.some.injEq] using eq
  funext i
  obtain ⟨k,e⟩ := late i
  have eq := congrArg Prod.snd (congrFun h k)
  simpa only [projected,e,own,Option.some.injEq] using eq

#print axioms projectInj
end Seam.Assignment
end

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Reentry.Uniform2754.HighSource.Rolling
variable [Fintype N] [DecidableEq N]


open Assignment
variable {H D : Type} [Fintype H] [DecidableEq H] [Fintype D]
  {start : H → Choice} {b : H → Run} {A B : Chart}

theorem packetDirect (v : Vector11 → ℚ) (low : ∀ j,0 ≤ v j)
    (C : N → Center.Row p w) (a : Fin n → BidRow PairBid p w q) (labels : Fin n → H)
    (f : Job D H) (y : Named D A.D B.D start b)
    (early : ∀ i,∃ k,labels k=(Assignment.front start b y).2 i)
    (late : ∀ i,∃ k,labels k=back start b y i)
    (member : ∀ e ∈ picks A B,∀ k,
      projected (A:=A) (B:=B) (Assignment.front start b y).2 (back start b y) labels e k ∈ (a k).choices)
    (bound : ∀ e ∈ picks A B,
      f (Assignment.front start b y).1 (writeAt (Assignment.front start b y).2 e.1) (writeAt (back start b y) e.2) ≤
      fixed v C a (projected (A:=A) (B:=B) (Assignment.front start b y).2 (back start b y) labels e)) :
    packet start b A B f y ≤ direct v C a := by
  let Y := projected (A:=A) (B:=B) (Assignment.front start b y).2 (back start b y) labels
  rw [byChoice]
  trans ∑ i ∈ (picks A B).image Y, fixed v C a i
  · rw [sum_image (projectInj (A:=A) (B:=B) _ _ _ early late).injOn]
    have h := sum_le_sum bound
    rw [picks,sum_product] at h
    exact h
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun i hi _ => fixedLow v low C a hi)
  intro i hi
  obtain ⟨e,he,rfl⟩ := mem_image.mp hi
  exact Fintype.mem_piFinset.mpr (member e he)

#print axioms packetDirect
end Seam.PhysicalSum
end

namespace Seam.Assignment
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754
open Reentry.Partial.Flex.Wide.History2754.Draws
section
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
end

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
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
