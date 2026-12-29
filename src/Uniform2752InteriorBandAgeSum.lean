import Uniform2752InteriorBandBins

/-! Sum over unrestricted positions after recording the ordered
ages. The column budget can depend on the named destination. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
open scoped Classical
set_option autoImplicit false

noncomputable section

variable {n : ℕ}

theorem bins_bound (f : ℕ → ℚ) (f0 : ∀ s, 0 ≤ f s)
    (w : Fin n → Fin 3 → Fin 33 → ℚ) (u : Fin n → ℚ)
    (w0 : ∀ i j x, 0 ≤ w i j x) (cap : ∀ i j, ∑ x, w i j x ≤ units j * u i) :
    (∑ g : Fin n → Fin 3, (∑ p : Fin n → Fin 33, ∏ i, w i (g i) (p i)) *
      f (min 128 (∑ i, span (g i)))) ≤ bins f n 0 * ∏ i, u i := by
  rw [bins_eq,sum_mul]
  refine sum_le_sum fun g _ => ?_
  have e : (∑ p : Fin n → Fin 33, ∏ i, w i (g i) (p i)) = ∏ i, ∑ x, w i (g i) x := by
    rw [Fintype.prod_sum]
  rw [e,zero_add,mul_right_comm _ (f _),← prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right
    (prod_le_prod (fun i _ => sum_nonneg fun x _ => w0 i _ x) (fun i _ => cap i _)) (f0 _)

def age (x : Arc) : Fin 3 := ⟨x.1.val - 3,by omega⟩

theorem erased_width (p : Fin n → Arc) (inj : Function.Injective p)
    (inside : ∀ i, interior (p i)) :
    ∑ x ∈ univ.image p, width x = ∑ i, span (age (p i)) := by
  rw [sum_image inj.injOn]
  exact sum_congr rfl fun i _ => age_width _ (inside i)

theorem age_inj {x y : Arc} (a : interior x) (b : interior y)
    (e : age x = age y) (pos : x.2 = y.2) : x = y := by
  have h := congrArg Fin.val e
  have := a.1
  have := b.1
  simp only [age] at h
  exact Prod.ext (Fin.ext (by omega)) pos

#print axioms bins_bound
#print axioms erased_width
#print axioms age_inj
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
