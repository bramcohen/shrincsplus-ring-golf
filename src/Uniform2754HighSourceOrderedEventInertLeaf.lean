import Uniform2754HighSourceOrderedEventClosure
import Uniform2754HighSourceOrderedEventInert
/-!
`Inert` of `Uniform2754HighSourceOrderedEventClosure.lean` split into its resolve/arrival part `InertRA`
(proved for a departed companion in `Uniform2754HighSourceOrderedEventInert.lean`) and its pin part, the
departed pin dates `DepartedPins` (danieljperry-c2, CH46).  No `sorry`.  Additive.  Pure logic, no hypothesis.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
noncomputable section

variable (k : Fin 3) (x : Ticket) (PS : Fin 4 → ℕ → Finset Site)

theorem inert_iff (y : Ticket) (ref : ℕ) :
    Inert k x PS y ref ↔ InertRA k x y ref ∧ DepartedPins k PS y ref = ∅ := by
  constructor
  · intro h
    refine ⟨fun t ht ht' => ⟨fun hr => h t ht ht' (Or.inl hr), fun ho => h t ht ht' (Or.inr (Or.inl ho))⟩, ?_⟩
    rw [Finset.eq_empty_iff_forall_notMem]
    intro u hu
    unfold DepartedPins at hu
    rw [Finset.mem_filter, Finset.mem_Ioc] at hu
    obtain ⟨⟨hu1, hu2⟩, hp⟩ := hu
    have e : u = (u - 1) + 1 := by omega
    exact h (u - 1) (by omega) (by omega) (Or.inr (Or.inr (by rw [← e]; exact hp)))
  · rintro ⟨hRA, hP⟩ t ht ht' (hr | ho | hp)
    · exact (hRA t ht ht').1 hr
    · exact (hRA t ht ht').2 ho
    · have : t + 1 ∈ DepartedPins k PS y ref := by
        unfold DepartedPins
        rw [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨by omega, by omega⟩, hp⟩
      rw [hP] at this
      exact absurd this (Finset.notMem_empty _)

#print axioms inert_iff

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
