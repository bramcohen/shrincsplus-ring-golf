import Uniform2752InteriorJointTermImage
import Uniform2752InteriorParamLabels

/-! JointOriginalWitness2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ}

def requestDesc (d : Recipe k q) (i : TermIndex q) : Desc k q :=
  { d.raw with smallSeq := i.1, ordChoice := i.2.1 }

theorem originalSeen (S : Source k q) (Y : Bucket q × Ticket) (a : Bucket q) (r : Ticket)
    (i : TermIndex q) (nz : orderedTerm S Y a r i ≠ 0) :
    let d := S.get Y.1 Y.2
    d.raw.largeArcs ⊆ pool d.firstFrame (Event.tapes k a) (d.raw.date.val+1) →
    ∀ x : FullIndex (requestDesc d i), ∃ l, activeRequest d (requestDesc d i) a r x l := by
  intro d large x
  unfold orderedTerm at nz
  have both := left_ne_zero_of_mul nz
  rcases x with z | (j | ⟨s,j⟩)
  · exact (mem_filter.mp (large z.property)).2
  · exact (mem_filter.mp (smallSeen (d := d) (a := a) (v := i.1)
      (left_ne_zero_of_mul both) j)).2
  · have on : slotMass (Event.tapes k a) (Event.path k r) (Event.digits ∘ a)
        (Event.digits r) (d.slot s) s.val (i.2.1 s) ≠ 0 :=
      fun zero => right_ne_zero_of_mul both (prod_eq_zero (mem_univ s) zero)
    exact requested (p := Event.tapes k a) (w := Event.path k r)
      (u := Event.digits ∘ a) (v := Event.digits r) (S := d.slot s) (t := s.val)
      (o := i.2.1 s) on j

variable {J : Type} (k : Fin 3) (f : J ↪ Fin q) (a : Bucket q) (r : Ticket) (tag : Pins J)
local notation "Y" => putCols k f (a,r) tag

theorem originalLarge (lo : 4 ≤ q) (hi : q ≤ 28) (menu : Finset Arc → ℕ) :
    let d := (fromTickets k q lo hi menu).get Y.1 Y.2
    d.raw.largeArcs ⊆ pool d.firstFrame (Event.tapes k a) (d.raw.date.val+1) := by
  intro d
  have large : d.raw.largeArcs ⊆ pool d.firstFrame (Event.tapes k Y.1) (d.raw.date.val+1) :=
    (minimal_exists (firstPool k Y.1 Y.2 (deepDate k Y.1 Y.2))).choose_spec.1
  intro z hz
  obtain ⟨mem,l,hl⟩ := mem_filter.mp (large hz)
  exact mem_filter.mpr ⟨mem,l,(markerPins k f a r tag d.firstFrame (d.raw.date.val+1) z.1.val z.2.val (by
    have := d.raw.date.isLt
    have := z.1.isLt
    omega) l).mp hl⟩

theorem originalWitness (lo : 4 ≤ q) (hi : q ≤ 28) (menu : Finset Arc → ℕ) (i : TermIndex q)
    (nz : orderedTerm (fromTickets k q lo hi menu) Y a r i ≠ 0) :
    let d := (fromTickets k q lo hi menu).get Y.1 Y.2
    ∀ x : FullIndex (requestDesc d i),
      let P := activeRequest d (requestDesc d i) a r x
      ∃ l, leastLabel P = some l ∧ P l ∧ ∀ j, P j → l ≤ j := by
  intro d x
  exact labelSpec (originalSeen _ Y a r i nz (originalLarge k f a r tag lo hi menu) x)

#print axioms originalSeen
#print axioms originalLarge
#print axioms originalWitness
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
