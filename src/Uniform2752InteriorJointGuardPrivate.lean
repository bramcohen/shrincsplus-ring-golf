import Uniform2752InteriorJointGuard

/-! InteriorJointClosure2752 section 2.4 (1): every element of the minimal
guard witness set has a private bit, supplied by no centre and by no other
element of the set. So in every order of the set each new element adds a bit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
open Finset Contacts Contacts.GuardMask
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {H : Type} [Fintype H] [DecidableEq H] (a : H → Contacts.End) (b : Contacts.End)

theorem guardMin_private {C : List H} (g : Contacts.Guard a b) {h : H}
    (hh : h ∈ guardMin a b C) :
    ∃ i : Fin 4, Masks.supplies (a h) b i ∧
      ∀ h' ∈ C ++ ((guardMin a b C).erase h).toList, ¬ Masks.supplies (a h') b i := by
  obtain ⟨mem, -⟩ := guardMin_card a b (C := C) g
  have ne : (guardSets a b C).Nonempty := ⟨_, mem⟩
  obtain ⟨-, least⟩ := guardMin_spec a b ne
  set S := guardMin a b C with hS
  have out : ∀ x ∈ S, x ∉ C := (mem_filter.mp mem).2.1
  have full : union a b (C ++ S.toList) = 15 := (mem_filter.mp mem).2.2
  have notMem : S.erase h ∉ guardSets a b C := by
    intro m
    have := least _ m
    rw [card_erase_of_mem hh] at this
    have pos : 0 < S.card := card_pos.mpr ⟨h, hh⟩
    omega
  have short : union a b (C ++ (S.erase h).toList) ≠ 15 := by
    intro u
    exact notMem (mem_filter.mpr ⟨mem_univ _, fun x hx => out x (mem_of_mem_erase hx), u⟩)
  rw [Ne, union_eq_15] at short
  push Not at short
  obtain ⟨i, none⟩ := short
  rw [union_eq_15] at full
  obtain ⟨w, hw, sw⟩ := full i
  refine ⟨i, ?_, none⟩
  rcases List.mem_append.mp hw with hc | hs
  · exact absurd sw (none w (List.mem_append_left _ hc))
  · by_cases e : w = h
    · exact e ▸ sw
    · exact absurd sw (none w (List.mem_append_right _
        (mem_toList.mpr (mem_erase.mpr ⟨e, mem_toList.mp hs⟩))))

#print axioms guardMin_private
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint
