import Uniform2754BlockCut
import Uniform2754BlockSemantics
namespace Uniform2754.Block
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Paths
open BlockCut Finset _root_.Alias29.Alphabet
open scoped Classical
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000

def total (w : Fin 4 → ℕ) := w 0 + w 1 + w 2 + w 3

theorem fixed (z : Rank) : total (vec 2 z) = 12 := by
  exact (middleOK z.val z.isLt).2.2.2.2

theorem atLeastOne (y x : Fin 4 → ℕ) (h : total x ≤ total y) :
    ∃ i, x i ≤ y i := by
  by_contra! f
  unfold total at h
  have a := f 0
  have b := f 1
  have c := f 2
  have d := f 3
  omega

variable {H : Type} [Fintype H] (r : H → Run) (tag : H → Fin 4 → ℕ) (x : Fin 4 → ℕ)

theorem initialHit (h : H) (j : ℕ) (e : r h = .initial j)
    (s : total x ≤ total (tag h)) : ∃ i, exactAt r tag x i := by
  by_cases a : j < 4
  · refine ⟨⟨j,a⟩,h,?_⟩
    simp [e,Run.atSlot,pays,automatic]
  obtain ⟨i,hi⟩ := atLeastOne _ _ s
  refine ⟨i,h,?_⟩
  simp [e,Run.atSlot,show i.val < j by omega,pays,compares,hi]

theorem noFourth (s : ∀ h, total x ≤ total (tag h)) (few : (fresh r).card < 8) :
    noHitExact r tag x univ ↔ noHitCut r tag x univ := by
  refine ⟨fun n i _ c => ?_,fun n i hi e => n i hi (Or.inl e)⟩
  have crowded := c.resolve_left (n i (mem_univ i))
  have pos : 0 < (old r i).card := by omega
  obtain ⟨h,hh⟩ := card_pos.mp pos
  have o := (mem_filter.mp hh).2
  obtain ⟨j,e⟩ : ∃ j, r h = .initial j := by
    cases b : r h <;> simp [b,original] at o ⊢
  obtain ⟨u,hu⟩ := initialHit r tag x h j e (s h)
  exact n u (mem_univ u) hu

theorem noFourthMiddle (w : H → Rank) (t : Rank) (few : (fresh r).card < 8) :
    noHitExact r (fun h => vec 2 (w h)) (vec 2 t) univ ↔
    noHitCut r (fun h => vec 2 (w h)) (vec 2 t) univ :=
  noFourth _ _ _ (fun h => by rw [fixed, fixed]) few
#print axioms noFourthMiddle
end Uniform2754.Block
