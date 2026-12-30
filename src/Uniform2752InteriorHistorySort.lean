import Uniform2752InteriorHistoryStrings

/-! Sum canonical arrival strings with their dated factorials before
using the all-strings bound. Only the sorting permutation is read. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {D : Type} [Fintype D] [DecidableEq D] {m : ℕ}
variable (p : StringAt m D → Equiv.Perm (Fin m))

theorem canonical_sum (inv : Invariant p) (W : StringAt m D → ℚ) (nn : ∀ a, 0 ≤ W a) :
    (∑ a ∈ univ.image (canonical p), W a / ties a) ≤
      (∑ x, W (canonical p x)) / m.factorial := by
  have mem : ∀ x ∈ (univ : Finset (StringAt m D)), canonical p x ∈ univ.image (canonical p) :=
    fun x hx => mem_image_of_mem _ hx
  rw [← sum_fiberwise_of_maps_to mem (fun x => W (canonical p x)),Finset.sum_div]
  refine sum_le_sum fun a ha => ?_
  have fixed : canonical p a = a := by
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact inv x (p x)
  have size : (m.factorial : ℚ) ≤ (strings p a).card * (ties a : ℚ) := by
    exact_mod_cast strings_lower p inv a fixed
  have pos : 0 < ties a := prod_pos fun _ _ => Nat.factorial_pos _
  have den : (0 : ℚ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have eq : ∑ x ∈ strings p a, W (canonical p x) = (strings p a).card * W a := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun x hx => congrArg W (mem_filter.mp hx).2
  change W a / ties a ≤ (∑ x ∈ strings p a, W (canonical p x)) / m.factorial
  rw [eq,div_le_div_iff₀ (by exact_mod_cast pos : (0 : ℚ) < ties a) den]
  exact (mul_le_mul_of_nonneg_left size (nn a)).trans_eq (by ring)

theorem canonical_bill (inv : Invariant p) (price : D → ℚ) (c B : ℚ) (pos : 0 < B)
    (w : StringAt m D → ℚ) (nn : ∀ a, 0 ≤ w a)
    (symm : ∀ x, w (canonical p x) = w x) :
    (∑ a ∈ univ.image (canonical p),
      (w a * ∏ i, net (price (a i)) c i.val) / ties a) / (2*B)^m ≤
      (∑ x, w x * ∏ i, net (price (x (p x i))) c i.val) / divisor B m := by
  have h := canonical_sum p inv (fun a => w a * ∏ i, net (price (a i)) c i.val)
    (fun a => mul_nonneg (nn a) (prod_nonneg fun i _ => le_max_right _ _))
  simp only [symm] at h
  rw [divisor,mul_comm ((2*B)^m),← div_div]
  exact div_le_div_of_nonneg_right h (by positivity)

#print axioms canonical_sum
#print axioms canonical_bill
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Arrival
