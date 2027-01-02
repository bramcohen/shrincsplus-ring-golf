import Uniform2752InteriorBandDirectSet
import Uniform2752InteriorBandDirectPrice
import Uniform2752InteriorBandSeparation

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Finset
open scoped Classical
set_option autoImplicit false

set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

section
theorem bounds : ∀ x ∈ donors, -512 ≤ left 11 x ∧ right 11 x ≤ 1536 := by
  decide +kernel

theorem sep : ∀ x ∈ donors, ∀ y ∈ donors, hi x ≤ lo y → right 11 x ≤ left 11 y := by
  decide +kernel

theorem older : ∀ x ∈ donors, ∀ y ∈ donors, 2 ≤ x.1.val → 2 ≤ y.1.val →
    lo x < lo y → hi x < hi y → hi x ≤ lo y := by
  decide +kernel

variable {S : Finset Arc} {r : ℤ} {x y : Arc}

theorem overlap (sx : x ∈ donors) (sy : y ∈ donors) (a : Hit 11 r x) (b : Hit 11 r y) :
    lo y < hi x := by
  obtain ⟨_,u,l,h,e⟩ := a
  obtain ⟨_,v,l',h',e'⟩ := b
  obtain ⟨a,b⟩ := bounds x sx
  obtain ⟨c,d⟩ := bounds y sy
  by_contra! bad
  have := sep x sx y sy bad
  unfold same at e e'
  omega

theorem at_most_two (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 11 r x) :
    S.card ≤ 2 := by
  by_cases ne : S.Nonempty
  · obtain ⟨a,ha,first⟩ := S.exists_min_image lo ne
    obtain ⟨b,hb,last⟩ := S.exists_max_image lo ne
    have inc : S ⊆ {a,b} := by
      intro x hx
      by_cases ax : a = x
      · simp [ax]
      by_cases xb : x = b
      · simp [xb]
      have l := (h.strict ha hx ax (first x hx)).1
      have r' := (h.strict hx hb xb (last x hx)).1
      exact False.elim (lt_asymm (h.skip ha hx hb l r')
        (overlap (sub ha) (sub hb) (hit a ha) (hit b hb)))
    exact (card_le_card inc).trans (by simpa using card_insert_le a {b})
  simp [not_nonempty_iff_eq_empty.mp ne]

theorem one_old (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 11 r x) :
    (S.filter fun x => 2 ≤ x.1.val).card ≤ 1 := by
  have bad (x y : Arc) (hx : x ∈ S) (hy : y ∈ S) (a : 2 ≤ x.1.val) (b : 2 ≤ y.1.val)
      (ne : x ≠ y) (le : lo x ≤ lo y) : False := by
    obtain ⟨l,u⟩ := h.strict hx hy ne le
    exact (not_le.mpr (overlap (sub hx) (sub hy) (hit x hx) (hit y hy)))
      (older x (sub hx) y (sub hy) a b l u)
  refine card_le_one.mpr fun x hx y hy => ?_
  obtain ⟨hx,a⟩ := mem_filter.mp hx
  obtain ⟨hy,b⟩ := mem_filter.mp hy
  by_contra ne
  exact (le_total (lo x) (lo y)).elim (bad x y hx hy a b ne) (bad y x hy hx b a (Ne.symm ne))
end

variable {S : Finset Arc} {r : ℤ} {n : ℕ}

theorem single {f : Arc → ℚ} {a : ℚ} (a0 : 0 ≤ a) (card : S.card ≤ 1)
    (cap : ∀ x ∈ S, f x ≤ a) : ∑ x ∈ S, f x ≤ a := by
  refine (sum_le_sum cap).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_of_le_one_left a0 (by exact_mod_cast card)

theorem ten_sum (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 10 r x)
    (dest : 1536 ≤ r ∧ r ≤ 2048) : ∑ x ∈ S, price 10 x ≤ 13 := by
  have f (x : Arc) (hx : x ∈ S) : far x := by
    by_contra bad
    obtain ⟨l,u⟩ := ten_far x (sub hx) bad
    obtain ⟨_,z,a,b,e⟩ := hit x hx
    unfold same at e
    omega
  have one := far_one h sub
  rw [filter_true_of_mem f] at one
  refine single (by norm_num) one fun x hx => ?_
  simpa using price_le (by decide : 0 < 1) (ten_cap x (sub hx) (f x hx))

theorem eleven_sum (h : Minimal S) (sub : S ⊆ donors) (hit : ∀ x ∈ S, Hit 11 r x) :
    ∑ x ∈ S, price 11 x ≤ 10 := by
  have point (x : Arc) (hx : x ∈ S) : price 11 x ≤ 3 + (if 2 ≤ x.1.val then 4 else 0) := by
    have e := price_le (by decide : 0 < 1) (eleven_cap x (sub hx))
    split_ifs at e ⊢ <;> norm_num at e ⊢ <;> linarith
  refine (sum_le_sum point).trans ?_
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have a : (S.card : ℚ) ≤ 2 := by exact_mod_cast at_most_two h sub hit
  have b : ((S.filter fun x => 2 ≤ x.1.val).card : ℚ) ≤ 1 := by exact_mod_cast one_old h sub hit
  linarith

theorem endpoints (h : Minimal S) (sub : S ⊆ donors) {a b : ℚ}
    (a0 : 0 ≤ a) (b0 : 0 ≤ b)
    (f : ∀ x ∈ S, far x → price n x ≤ a) (g : ∀ x ∈ S, near x → price n x ≤ b) :
    ∑ x ∈ S, price n x ≤ a + b + ∑ x ∈ S with mid x, price n x := by
  have split : ∑ x ∈ S, price n x =
      (∑ x ∈ S with far x, price n x) + (∑ x ∈ S with near x, price n x) +
        ∑ x ∈ S with mid x, price n x := by
    simp only [sum_filter,← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    have no : ¬ (far x ∧ near x) := by
      have p := Nat.two_pow_pos x.1.val
      unfold far near
      omega
    by_cases fx : far x <;> by_cases nx : near x <;> simp_all [mid]
  rw [split]
  exact add_le_add (add_le_add
    (single a0 (far_one h sub) (fun x hx => f x (mem_filter.mp hx).1 (mem_filter.mp hx).2))
    (single b0 (near_one h sub) (fun x hx => g x (mem_filter.mp hx).1 (mem_filter.mp hx).2))) le_rfl

end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
