import Uniform2754HighSourceOwnership
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Debt
open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {H : Type} (p : Tapes H) (w : Path) (u : H → ℕ → ℕ) (v : ℕ → ℕ)

def paid (t : ℕ) (Q : Finset Site) := ∀ x ∈ Q, Contacts.Joined p (46-t) t x

def push (t : ℕ) (Q : Finset Site) : Finset Site :=
  univ.filter (fun y => (∃ x ∈ Q, ∃ b, step x b=y) ∧ ¬Sent p t y)

theorem push_iff {t : ℕ} (ht : t<46) (Q : Finset Site) :
    paid p t Q ↔ paid p (t+1) (push p t Q) := by
  unfold paid
  rw [show 46-t=46-(t+1)+1 by omega]
  constructor
  · intro h y m
    obtain ⟨_,⟨x,hx,b,rfl⟩,absent⟩ := mem_filter.mp m
    have a := h x hx
    rw [Contacts.Joined] at a
    exact (a b).resolve_right absent
  · intro h x hx
    rw [Contacts.Joined]
    intro b
    by_cases a : Sent p t (step x b)
    · exact Or.inr a
    exact Or.inl (h _ (mem_filter.mpr ⟨mem_univ _,⟨x,hx,b,rfl⟩,a⟩))

def advance (t : ℕ) (Q : Finset Site) : Finset Site :=
  insert (Sibling w t) (push p t Q) |>.filter (fun y =>
    (y ∈ push p t Q ∨ ¬GoodSend p w u v t) ∧ ¬Visited p (t+1) y ∧ y ≠ w.site (t+1))

theorem advance_iff {t : ℕ} (ht : t<44)
    (target : Contacts.Joined p (46-(t+1)) (t+1) (w.site (t+1))) (Q : Finset Site) :
    paid p t Q ∧ Valid p w u v t ↔ paid p (t+1) (advance p w u v t Q) := by
  rw [push_iff p (by omega : t<46)]
  unfold Valid
  rw [show 45-t=46-(t+1) by omega]
  constructor
  · rintro ⟨h,g⟩ y m
    obtain ⟨d,e,_⟩ := mem_filter.mp m
    rcases mem_insert.mp d with rfl | f
    · rcases e with f | f
      · exact h _ f
      exact g.resolve_right f
    exact h _ f
  · intro h
    have rest (y : Site) (m : y ∈ insert (Sibling w t) (push p t Q))
        (f : y ∈ push p t Q ∨ ¬GoodSend p w u v t) :
        Contacts.Joined p (46-(t+1)) (t+1) y := by
      by_cases a : Visited p (t+1) y
      · exact visitedJoined p y _ _ a
      by_cases b : y = w.site (t+1)
      · exact b.symm ▸ target
      exact h y (mem_filter.mpr ⟨m,f,a,b⟩)
    refine ⟨fun y m => rest y (mem_insert_of_mem m) (.inl m),?_⟩
    by_cases g : GoodSend p w u v t
    · exact .inr g
    exact .inl (rest _ (mem_insert_self _ _) (.inr g))

#print axioms advance_iff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Debt
