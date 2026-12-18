import Uniform2754HighSourceShape
import Uniform2754HighSourceLength
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable (k : Fin 3) (n i h : ℕ) (hh : h≤11)

def selected (hh : h≤11) (x : Ticket) (b : Bucket n) : List (Cover.Mark (Fin n)) :=
  if e : whole i h k n b x then (physicalShapes k n i h x b e hh).choose else []

def menu (hh : h≤11) (x : Ticket) :=
  (univ.filter (fun b : Bucket n => whole i h k n b x)).image (selected k n i h hh x)

theorem menuValid (hh : h≤11) (x : Ticket) (xs : List (Cover.Mark (Fin n)))
    (m : xs ∈ menu k n i h hh x) :
    3≤xs.length ∧ xs.length≤n+2 ∧ (repeatedSet xs).card≤2 ∧
      xs.length=(owners xs).card+(repeatedSet xs).card ∧
      ∃ b : Bucket n, whole i h k n b x ∧
        Cover.Complete (firstFrame k x i) (Event.tapes k b) (i+1) h xs := by
  obtain ⟨b,hb,rfl⟩ := mem_image.mp m
  have e := (mem_filter.mp hb).2
  rw [selected,dif_pos e]
  obtain ⟨p,l,_⟩ := (physicalShapes k n i h x b e hh).choose_spec
  exact ⟨l,atMostLoad p hh,returnCount p hh,census p hh,⟨b,e,p⟩⟩

theorem inMenu (hh : h≤11) (x : Ticket) (b : Bucket n) (e : whole i h k n b x) :
    ∃ xs ∈ menu k n i h hh x, shape k (Event.path k x) i xs b := by
  refine ⟨_,mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,e⟩,rfl⟩,?_⟩
  rw [selected,dif_pos e]
  exact (physicalShapes k n i h x b e hh).choose_spec.2.2

theorem priceMenu (hh : h≤11) (K : Occurrence)
    (cost : Ticket → List (Cover.Mark (Fin n)) → ℚ)
    (each : ∀ x xs, xs ∈ menu k n i h hh x →
      probability (fun b => K k n b x ∧ shape k (Event.path k x) i xs b) ≤ cost x xs) :
    occurrenceCost (retain (whole i h) K) k n ≤
      Load.unitCap k * avg (fun x => ∑ xs ∈ menu k n i h hh x, cost x xs) := by
  refine casesCost k n _ _ (fun x xs b => K k n b x ∧ shape k (Event.path k x) i xs b) _ ?_ each
  intro x b e
  obtain ⟨xs,m,g⟩ := inMenu k n i h hh x b e.1
  exact ⟨xs,m,e.2,g⟩
#print axioms priceMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
