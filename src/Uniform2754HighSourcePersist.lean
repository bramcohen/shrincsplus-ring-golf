import Alias29ContactsPairTier
import Alias29ContactsEvents

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Finset Contacts Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

variable (k : Fin 3) {n : ℕ} (a : Bucket n) (y x : Ticket)

theorem regularMore (h : Event.regular k a x) :
    Event.regular k (more n a y) x := by
  constructor
  · intro j hj
    rcases h.1 j hj with t|⟨p,r,u⟩
    · exact Or.inl (Event.joined_mono k a (more n a y)
        (fun i => ⟨i.succ,moreAt ..⟩) _ _ _ t)
    exact Or.inr ⟨p.succ,by simp only [Event.tapes,moreAt];exact r,
      by simp only [Function.comp_apply,moreAt];exact u⟩
  have p := h.2
  rw [Masks.splitGuard] at p ⊢
  intro i
  obtain ⟨j,t⟩ := p i
  exact ⟨j.succ,by simp only [Function.comp_apply,moreAt];exact t⟩

theorem notParent {x y : Site} {d : Bool} (h : x≠y) (g : x≠source y d) :
    ¬Pair x (step y d) := by
  rintro (e|e)
  · exact g (requiredSource h e.symm).1
  exact g (requiredSource h e.symm).1

/-- Adding a helper can destroy a first deep event. Keep one unsupplied
    direction fixed, and exclude exactly three sites for the new helper. -/
theorem persists {i : ℕ} (h : deepAt i k n a x) :
    ∃ z : Site, ∀ y : Ticket,
      (Event.path k y).site i ≠ (Event.path k x).site i →
      (Event.path k y).site i ≠ source ((Event.path k x).site i) (!((Event.path k x).dir i)) →
      (Event.path k y).site (i+1) ≠ z →
      deepAt i k (n+1) (more n a y) x := by
  obtain ⟨regular,hi,nd,ni,prior⟩ := h
  unfold Immediate at ni
  push Not at ni
  obtain ⟨d,missing⟩ := ni
  let s := Sibling (Event.path k x) i
  refine ⟨source s d,?_⟩
  intro y no1 no2 no3
  have np : ¬Pair ((Event.path k y).site i) s := notParent no1 no2
  have noVisit : (Event.path k y).site (i+1) ≠ s := by
    rw [Path.follows]
    intro e
    apply np
    cases hb : (Event.path k y).dir i
    · exact Or.inl (by rw [←hb];exact e.symm)
    exact Or.inr (by rw [←hb];exact e.symm)
  refine ⟨regularMore k a y x regular,hi,?_,?_,?_⟩
  · rintro (⟨j,e⟩|⟨j,e,u⟩)
    · cases j using Fin.cases with
      | zero => exact noVisit e
      | succ j => exact nd (Or.inl ⟨j,by simpa only [Event.tapes,moreAt] using e⟩)
    cases j using Fin.cases with
    | zero =>
      have e' : step ((Event.path k y).site i) (!(Event.turn y i)) = s := e
      apply np
      cases hb : !(Event.turn y i)
      · exact Or.inl (by rw [←hb];exact e'.symm)
      exact Or.inr (by rw [←hb];exact e'.symm)
    | succ j =>
      exact nd (Or.inr ⟨j,by simpa only [Event.tapes,moreAt] using e,
        by simpa only [Function.comp_apply,moreAt] using u⟩)
  · intro ha
    obtain ⟨j,e⟩ := ha d
    cases j using Fin.cases with
    | zero => exact notParent noVisit no3 e
    | succ j => exact missing j (by simpa only [Event.tapes,moreAt] using e)
  intro j hj
  rcases prior j hj with (⟨p,t⟩|⟨p,t,u⟩)|m
  · exact Or.inl (Or.inl ⟨p.succ,by simp only [Event.tapes,moreAt];exact t⟩)
  · exact Or.inl (Or.inr ⟨p.succ,by simp only [Event.tapes,moreAt];exact t,
      by simp only [Function.comp_apply,moreAt];exact u⟩)
  right
  intro c
  obtain ⟨p,r⟩ := m c
  exact ⟨p.succ,by simp only [Event.tapes,moreAt];exact r⟩

#print axioms persists
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
