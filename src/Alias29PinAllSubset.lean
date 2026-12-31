import Alias29ContactsGuard
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset
variable {H : Type} [DecidableEq H] {a : H → End} {b : End}
theorem fourGuard (h : Guard a b) :
    ∃ s : Finset H, s.card ≤ 4 ∧ Guard (fun j : ↥s => a j.val) b ∧ ∀ j ∈ s, Affects (a j) b := by
  obtain ⟨⟨x,hx⟩,⟨y,hy⟩,r⟩ := h
  rcases r with ⟨z,hz⟩|r
  · let s : Finset H := {x,y,z}
    have v : s.card ≤ 4 := by
      have l := card_insert_le x ({y,z} : Finset H)
      have k := card_insert_le y ({z} : Finset H)
      rw [card_singleton] at k
      unfold s;omega
    refine ⟨s,v,⟨⟨⟨x,by simp [s]⟩,hx⟩,⟨⟨y,by simp [s]⟩,hy⟩,.inl ⟨⟨z,by simp [s]⟩,hz⟩⟩,?_⟩
    intro j e
    simp only [s,mem_insert,mem_singleton] at e
    rcases e with rfl|rfl|rfl
    · exact .inr (.inl hx)
    · exact .inr (.inr (.inl hy))
    exact .inl hz
  choose f hf using r
  let s : Finset H := {x,y,f false,f true}
  have v : s.card ≤ 4 := by
    have l := card_insert_le x ({y,f false,f true} : Finset H)
    have k := card_insert_le y ({f false,f true} : Finset H)
    have i := card_insert_le (f false) ({f true} : Finset H)
    rw [card_singleton] at i
    unfold s;omega
  refine ⟨s,v,⟨⟨⟨x,by simp [s]⟩,hx⟩,⟨⟨y,by simp [s]⟩,hy⟩,.inr fun d =>
    ⟨⟨f d,by cases d <;> simp [s]⟩,hf d⟩⟩,?_⟩
  intro j e
  simp only [s,mem_insert,mem_singleton] at e
  rcases e with rfl|rfl|q|q
  · exact .inr (.inl hx)
  · exact .inr (.inr (.inl hy))
  · rw [q];exact .inr (.inr (.inr ⟨false,hf false⟩))
  rw [q];exact .inr (.inr (.inr ⟨true,hf true⟩))
#print axioms fourGuard
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
-- probe orig032 1231
