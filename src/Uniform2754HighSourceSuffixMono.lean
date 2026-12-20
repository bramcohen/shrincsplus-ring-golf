import Uniform2754HighSourceExchange
-- amine-s1, CH37. DRAFT, UNTESTED (not built). Task (A) from the early-join review: the suffix of `sides` is monotone in the helper set.
-- `First` is NOT monotone (it carries "not Direct, not Immediate" on day i), so only `suffix` is stated; `sides` is not.
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n m : ℕ} (x : Ticket) (i : ℕ)

theorem validMono (a : Bucket n) (b : Bucket m) (h : ∀ l, ∃ j, b j = a l) (t : ℕ)
    (v : Event.valid k a x t) : Event.valid k b x t := by
  rcases v with v|⟨p,q,r⟩
  · exact Or.inl (Event.joined_mono k a b h _ _ _ v)
  · obtain ⟨p',ep⟩ := h p
    exact Or.inr ⟨p',(congrArg (fun z => Sibling (Event.path k z) t) ep).trans q,
      by simp only [Function.comp_apply,ep];exact r⟩

/-- Adding helpers (any bucket containing every ticket of `a`) keeps the suffix of the failure date. -/
theorem suffixMono (a : Bucket n) (b : Bucket m) (h : ∀ l, ∃ j, b j = a l)
    (s : suffix k n x i a) : suffix k m x i b := by
  refine ⟨fun t lo hi => validMono k x a b h t (s.1 t lo hi),?_⟩
  obtain ⟨⟨c,w⟩,⟨d,z⟩,v⟩ := s.2
  obtain ⟨c',ec⟩ := h c
  obtain ⟨d',ed⟩ := h d
  refine ⟨⟨c',by simp only [Function.comp_apply,ec];exact w⟩,
    ⟨d',by simp only [Function.comp_apply,ed];exact z⟩,?_⟩
  rcases v with ⟨l,r⟩|u
  · obtain ⟨l',el⟩ := h l
    exact Or.inl ⟨l',by simp only [Function.comp_apply,el];exact r⟩
  right
  intro y
  obtain ⟨l,r⟩ := u y
  obtain ⟨l',el⟩ := h l
  exact ⟨l',by simp only [Function.comp_apply,el];exact r⟩

#print axioms suffixMono
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
