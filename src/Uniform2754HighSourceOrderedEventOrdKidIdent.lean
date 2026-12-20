import Uniform2754HighSourceOrderedEventOrdChainCoord
import Uniform2754HighSourceOrderedEventSetRec
/-!
Consecutive parents share a kid as SITES, and a run has at most `n + 1` kids.  DRAFT, UNTESTED (not built).  No `sorry`.  Additive, new names; imports OrdChainCoord (`cc`, `cc_inj`, `cc_sh`, `cc_step`) and SetRec (`kids`, `mem_kids`).
`step_sh_true` : `step (sh x) true = step x false` (equal as sites, by `cc_inj`; the site form of `kid_overlap`).
`kids_card_sh_insert` : `x in Y` gives `card (kids (insert (sh x) Y)) <= card (kids Y) + 1`: appending the next parent value adds at most ONE new kid (its false kid; the true kid is already a kid of `x`).
So a run of `n` consecutive parent values has at most `n + 1` kids (by induction on the run), the upper half of the count `n + 1` at stride 2.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section

theorem step_sh_true (x : Site) : step (sh x) true = step x false := by
  apply cc_inj
  rw [cc_step, cc_step, cc_sh]
  simp only [Bool.toNat_false, Bool.toNat_true, Nat.cast_zero, Nat.cast_one]
  ring

theorem kids_card_sh_insert (x : Site) (Y : Finset Site) (hx : x ∈ Y) :
    (kids (insert (sh x) Y)).card ≤ (kids Y).card + 1 := by
  have hmem : step (sh x) true ∈ kids Y :=
    (mem_kids Y _).2 ⟨x, hx, false, (step_sh_true x).symm⟩
  have hsub : kids (insert (sh x) Y) ⊆ insert (step (sh x) false) (kids Y) := by
    intro z hz
    obtain ⟨u, hu, b, rfl⟩ := (mem_kids _ z).1 hz
    rcases Finset.mem_insert.1 hu with rfl | hu
    · cases b
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hmem
    · exact Finset.mem_insert_of_mem ((mem_kids Y _).2 ⟨u, hu, b, rfl⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)

#print axioms step_sh_true
#print axioms kids_card_sh_insert

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
