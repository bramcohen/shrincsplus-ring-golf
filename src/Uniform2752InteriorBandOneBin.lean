import Uniform2752InteriorBandKeyHits
import Uniform2752InteriorBandAgeMult

/-! A bin can be charged by one remnant, and pays the full
weighted sum over the age orderings of that remnant. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Uniform2752InteriorBandSieveShortRef
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {n : ℕ}

def coefficient (k : BinKey) := k.2.2.1

def charge (k : BinKey) (R : Finset Arc) (g : Fin n → Fin 3) (v : ℚ) :=
  if hits k R g then v else 0

theorem one_bin (A : Finset (Finset Arc)) (valid : ∀ R ∈ A, R ⊆ arcs)
    (k : BinKey) (v : ℚ) (pos : 0 ≤ v) (n : ℕ) :
    ∑ R ∈ A, ∑ g : Fin n → Fin 3, (∏ i, units (g i)) * charge k R g v ≤
      (coefficient k : ℚ) * v := by
  let F (R : Finset Arc) := univ.filter fun g : Fin n → Fin 3 => hits k R g
  have e (R : Finset Arc) :
      (∑ g : Fin n → Fin 3, (∏ i, units (g i)) * charge k R g v) =
        (∑ g ∈ F R, ∏ i, units (g i)) * v := by
    unfold F
    rw [sum_mul,sum_filter]
    exact sum_congr rfl fun g _ => by simp [charge,mul_ite]
  simp_rw [e]
  by_cases ex : ∃ R ∈ A, (F R).Nonempty
  · obtain ⟨R,hr,g,hg⟩ := ex
    have h := (mem_filter.mp hg).2
    rw [sum_eq_single_of_mem R hr]
    · apply mul_le_mul_of_nonneg_right _ pos
      rw [coefficient,← h.2.2]
      exact paid_orders (F R) k.2.1 fun t ht => (mem_filter.mp ht).2.2.1
    · intro S hs ne
      have empty : F S = ∅ := by
        apply eq_empty_of_forall_notMem
        intro t ht
        exact ne (remnant_unique (valid S hs) (valid R hr)
          ((mem_filter.mp ht).2.1.trans h.1.symm))
      rw [empty,sum_empty,zero_mul]
  push Not at ex
  rw [sum_eq_zero (fun R hr => by rw [ex R hr,sum_empty,zero_mul])]
  exact mul_nonneg (Nat.cast_nonneg _) pos

#print axioms one_bin
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
