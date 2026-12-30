import HeavySiteAcquire2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Purchase
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open BandSites
variable (L : Layout X) (t : Slot) (w : Root X) (P : X → ℚ)

variable (S : Finset X)

def Singles := ∀ U, w.coeff U ≠ 0 → ∃ x ∈ S, U = {x} ∧ w.coeff U ≤ 1

theorem single_sum (sing : Singles w S) (J : Finset X) :
    acquire w.coeff P J =
      ∑ x ∈ S, if J ⊆ {x} then w.coeff {x} * P x else 0 := by
  let g : X → Finset X := fun x => {x}
  have inj : Set.InjOn g S := by
    intro x _ y _ eq
    simpa [g] using eq
  unfold acquire
  rw [← sum_subset (subset_univ (S.image g)) (by
    intro U _ out
    have zero : w.coeff U = 0 := by
      by_contra nz
      obtain ⟨x,h,rfl,_⟩ := sing U nz
      exact out (mem_image.mpr ⟨x,h,rfl⟩)
    simp [zero]),sum_image inj]
  simp [g]

theorem single_buy (sing : Singles w S) (pos : ∀ x, 0 ≤ P x)
    (p : ℚ) (high : ∀ x ∈ S, P x ≤ p)
    (plain : (S.card : ℚ) * p ≤ w.H)
    (rate : ∀ x ∈ S, p ≤ w.H * w.a x) : Covered w P := by
  have le (x : X) (hx : x ∈ S) : w.coeff {x} * P x ≤ p := by
    have h : w.coeff {x} ≤ 1 := by
      by_cases e : w.coeff {x} = 0
      · rw [e]; norm_num
      obtain ⟨_,_,_,b⟩ := sing _ e
      exact b
    exact (mul_le_of_le_one_left (pos x) h).trans (high x hx)
  intro J
  rw [single_sum w P S sing]
  by_cases empty : J = ∅
  · subst J
    simp only [empty_subset,if_true,prod_empty,mul_one]
    exact (sum_le_sum le).trans (by rw [sum_const,nsmul_eq_mul]; exact plain)
  by_cases yes : ∃ x ∈ S, J ⊆ {x}
  · obtain ⟨x,hx,sub⟩ := yes
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr empty
    have ex : y = x := mem_singleton.mp (sub hy)
    have e : J = {x} := Subset.antisymm sub (singleton_subset_iff.mpr (ex ▸ hy))
    subst J
    rw [sum_eq_single_of_mem x hx,if_pos (Subset.refl _),prod_singleton]
    · exact (le x hx).trans (rate x hx)
    intro y _ ne
    exact if_neg (by simpa [ne.symm])
  rw [sum_eq_zero (fun x hx => if_neg (fun sub => yes ⟨x,hx,sub⟩))]
  exact mul_nonneg w.hh (prod_nonneg fun x _ => w.ha x)

theorem reciprocal (sing : Singles w S) (pos : ∀ x, 0 ≤ P x)
    (p : ℚ) (high : ∀ x ∈ S, P x ≤ p)
    (plain : (S.card : ℚ) * p ≤ w.H)
    (rate : ∀ x ∈ S, 1 / (S.card : ℚ) ≤ w.a x) : Covered w P := by
  refine single_buy w P S sing pos p high plain fun x hx => ?_
  have card : (0:ℚ) < S.card := by exact_mod_cast card_pos.mpr ⟨x,hx⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (rate x hx) w.hh)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ card,mul_comm]
  exact plain
end Purchase

#print axioms Purchase.single_sum
#print axioms Purchase.single_buy
#print axioms Purchase.reciprocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
