import Uniform2752InteriorBandEndsMissing

/-! Preserve both indices of a sieve column under interior
deletions. Early ages are capped at two. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
open Finset Direct
open scoped Classical
noncomputable section
set_option autoImplicit false

def early (S : Finset Arc) : Fin 3 := S.inf fun x => ⟨min 2 x.1.val, by omega⟩

def col (S : Finset Arc) := 7 * (early S).val + tag near S

theorem early_iff (S : Finset Arc) (j : Fin 3) :
    j ≤ early S ↔ ∀ x ∈ S, j.val ≤ x.1.val := by
  rw [early,Finset.le_inf_iff]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  change j.val ≤ min 2 x.1.val ↔ _
  omega

theorem early_kept (S : Finset Arc) : early (retained S) = early S := by
  apply le_antisymm
  · rw [early_iff]
    intro x hx
    by_cases h : interior x
    · have := h.1
      omega
    exact (early_iff _ _).mp le_rfl x (mem_filter.mpr ⟨hx,h⟩)
  rw [early_iff]
  exact fun x hx => (early_iff S _).mp le_rfl x (mem_filter.mp hx).1

theorem col_kept (S : Finset Arc) : col (retained S) = col S := by
  rw [col,early_kept,kept near (Or.inr rfl),col]

theorem col_erase (S E : Finset Arc) (inside : ∀ x ∈ E, interior x) :
    col (S \ E) = col S := by
  rw [← col_kept (S \ E),preserve S inside,col_kept]

theorem tag_bound {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs) :
    tag near S < 7 := by
  by_cases h : ∃ x ∈ S, near x
  · obtain ⟨x,hx,a⟩ := h
    rw [present m valid (Or.inr rfl) hx a]
    omega
  rw [(zero _ _).mpr h]
  decide

theorem col_bound {S : Finset Arc} (m : Minimal S) (valid : S ⊆ arcs) : col S < 21 := by
  unfold col
  have := tag_bound m valid
  omega

#print axioms col_erase
#print axioms col_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Profile
