import Uniform2754IncompleteD1ChildAllowance

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {u : Frame n j} {x : Ticket}
variable {y : Fin n → Ticket} {b : Trace n j} {c : Choice n}

theorem chosenLane (legal : Legal k x y b) (m : matchesChoice k t x y b c) :
    (c ≠ .idle → t < j) ∧ (∀ l o, c = .pair l o → l ≠ o) ∧
    affected c ⊆ newUses b t := by
  cases c with
  | idle => simp [affected]
  | single l v far =>
    have lt : t < j := by
      by_contra no
      have h := m.1
      simp [atTime,no] at h
    exact ⟨fun _ => lt,by simp,by rw [uses_single m.1]; exact Subset.rfl⟩
  | pair l o =>
    have diff := (pairSites legal m).1
    obtain ⟨p,h,rfl,rfl⟩ := m
    have lt : t < j := by
      by_contra no
      simp [atTime,no] at h
    refine ⟨fun _ => lt,?_,?_⟩
    · rintro _ _ eq
      cases eq
      exact diff
    rw [(uses_pair h).1]
    intro i hi
    simp only [affected,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩

theorem singleChild (e : Frame.Exposure k t u) (z : TurnCase n) (price : Price)
    (q : Tariff n j) (V : Frame n j → Prop) (c : Choice n) (move : Move)
    (F d : Fin n → ℕ) (nn : 0 ≤ u.factor) (hi : j < 44)
    (site : ∀ x x', u.P x → u.P x' → (Event.path k x).site t = (Event.path k x').site t)
    (law : ∀ x y b, requirement e z q c x y b → Legal k x y b)
    (ready : ∀ x y b, requirement e z q c x y b → (∀ i, 1 ≤ F i) ∧
      ∀ i ∈ affected c, Dormant k x j (z.lanes e.waiting u.H e.activeSet t i)
        (d i) (F i) ∧ d i ≤ t)
    (next : ∀ x y b, requirement e z q c x y b → V (paidChild e z price c move F x b)) :
    childCover t V (requirement e z q c) (leafCost e z price c move d) := by
  by_cases p : ∃ x y b, requirement e z q c x y b
  · obtain ⟨x,y,b,h⟩ := p
    obtain ⟨lt,ne,_⟩ := chosenLane (law x y b h) h.2
    obtain ⟨pos,live⟩ := ready x y b h
    refine childCover.single _ (next x y b h) ?_
      (childAllowance e z price c move F d x b nn pos live lt hi ne)
    intro x' y' b' h'
    exact childHit _ _ h h' (law _ _ _ h') (site x x' h.1.2.1.1 h'.1.2.1.1)
  exact childCover.empty (fun x y b h => p ⟨x,y,b,h⟩) (leafNN e z price c move d nn)

#print axioms singleChild
#print axioms chosenLane
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
