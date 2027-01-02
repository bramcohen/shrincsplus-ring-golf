import Uniform2752InteriorBandKeyHits
import Uniform2752InteriorBandAgeMult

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

def shortRate (B : Finset BinKey) (v : BinKey → ℚ) : ByAge n :=
  fun R g => ∑ k ∈ B, charge k R g (v k)

theorem shortRate_nn {B : Finset BinKey} {v : BinKey → ℚ}
    (pos : ∀ k ∈ B, 0 ≤ v k) (R : Finset Arc) (g : Fin n → Fin 3) :
    0 ≤ shortRate B v R g := by
  exact sum_nonneg fun k hk => by unfold charge; split <;> [exact pos k hk; exact le_rfl]

theorem shortRate_ge {B : Finset BinKey} {v : BinKey → ℚ}
    (pos : ∀ k ∈ B, 0 ≤ v k) {R : Finset Arc} {g : Fin n → Fin 3}
    {k : BinKey} (hk : k ∈ B) (h : hits k R g) :
    v k ≤ shortRate B v R g := by
  have nn : ∀ a ∈ B, 0 ≤ charge a R g (v a) := by
    intro a ha
    unfold charge
    split
    · exact pos a ha
    exact le_rfl
  have le := single_le_sum nn hk
  rwa [charge,if_pos h] at le

theorem short_mass (d : Menu) (valid : ∀ S ∈ d.sets, S ⊆ arcs)
    (B : Finset BinKey) (v : BinKey → ℚ) (pos : ∀ k ∈ B, 0 ≤ v k) (n : ℕ) :
    mass d n (shortRate B v) ≤ ∑ k ∈ B, (coefficient k : ℚ) * v k := by
  let A := (d.picks n).image restOf
  have sub : ∀ R ∈ A, R ⊆ arcs := by
    intro R hr
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hr
    exact sdiff_subset.trans (valid p.1 (d.valid hp).1)
  unfold mass shortRate
  simp_rw [mul_sum]
  rw [show (∑ R ∈ A, ∑ g : Fin n → Fin 3, ∑ k ∈ B,
      (∏ i, units (g i)) * charge k R g (v k)) =
        ∑ k ∈ B, ∑ R ∈ A, ∑ g : Fin n → Fin 3,
          (∏ i, units (g i)) * charge k R g (v k) from by
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun R _ => sum_comm]
  exact sum_le_sum fun k hk => one_bin A sub k (v k) (pos k hk) n

end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
