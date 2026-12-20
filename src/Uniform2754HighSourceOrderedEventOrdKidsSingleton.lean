import Uniform2754HighSourceOrderedEventOrdChainCoord
import Uniform2754HighSourceOrderedEventSetRec
/-!
The two kids of a site are distinct, and `kids {x}` has exactly two elements.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports OrdChainCoord and SetRec only.
`step_ne` : `step x false <> step x true` (their `cc` differ by 2 and `2 <> 0` in `ZMod 2049`, `cc_inj`).
`kids_singleton` : `kids {x} = {step x false, step x true}`.   `kids_singleton_card` : `card (kids {x}) = 2`.
The base case of the exact count `n + 1` kids of a run of `n` consecutive parent values (with `OrdRunKidsCard` for the upper bound).
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem step_ne (x : Site) : step x false ≠ step x true := by
  intro h
  have h1 := congrArg cc h
  rw [cc_step, cc_step] at h1
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one] at h1
  have h2 : (2 : ZMod 2049) = 0 := by linear_combination -h1
  exact absurd h2 (by decide)

theorem kids_singleton (x : Site) : kids {x} = {step x false, step x true} := by
  ext z
  rw [mem_kids]
  simp only [Finset.mem_singleton, Finset.mem_insert]
  constructor
  · rintro ⟨u, rfl, b, rfl⟩
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨x, rfl, false, rfl⟩
    · exact ⟨x, rfl, true, rfl⟩

theorem kids_singleton_card (x : Site) : (kids {x}).card = 2 := by
  rw [kids_singleton, Finset.card_pair (step_ne x)]

#print axioms step_ne
#print axioms kids_singleton
#print axioms kids_singleton_card

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
