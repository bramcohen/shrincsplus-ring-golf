import Uniform2752InteriorBandErase

/-! Named destinations give ordered age choices. The recurrence
saturates at 128, where every possible gap has already been filled. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset
open scoped Classical
set_option autoImplicit false

noncomputable section

def span (j : Fin 3) : ℕ := 2^(4-j.val)
def units (j : Fin 3) : ℚ := (2:ℚ)^(4+j.val)-1

theorem age_width (x : Arc) (h : interior x) :
    width x = span ⟨x.1.val-3,by omega⟩ := by
  unfold width span
  have := h.1
  congr 1
  dsimp
  omega

def bins (f : ℕ → ℚ) : ℕ → ℕ → ℚ
  | 0, s => f (min 128 s)
  | i+1, s => ∑ j : Fin 3, units j * bins f i (min 128 (s + span j))

theorem bins_eq (f : ℕ → ℚ) (n s : ℕ) :
    bins f n s = ∑ g : Fin n → Fin 3,
      (∏ i, units (g i)) * f (min 128 (s + ∑ i, span (g i))) := by
  induction n generalizing s with
  | zero => simp [bins]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin 3)
    rw [bins,← Equiv.sum_comp e,Fintype.sum_prod_type]
    refine sum_congr rfl fun j _ => ?_
    rw [ih,mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [Fin.prod_univ_succ,Fin.sum_univ_succ]
    simp only [e,Fin.consEquiv,Equiv.coe_fn_mk,Fin.cons_zero,Fin.cons_succ,mul_assoc]
    have shift (b : ℕ) : min 128 (min 128 (s + span j) + b) =
        min 128 (s + (span j + b)) := by omega
    rw [shift]

theorem bins_step (f : ℕ → ℚ) (n s : ℕ) :
    bins f (n+1) s = 15 * bins f n (min 128 (s+16)) +
      31 * bins f n (min 128 (s+8)) + 63 * bins f n (min 128 (s+4)) := by
  rw [bins,Fin.sum_univ_three]
  norm_num [units,span]

#print axioms bins_eq
#print axioms bins_step
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
