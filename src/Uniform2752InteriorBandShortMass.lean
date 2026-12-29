import Uniform2752InteriorBandOneBin

/-! Sum the charges of all short bins, allowing the same
completion to be covered by more than one bin. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset Uniform2752InteriorBandSieveShortRef
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {n : ℕ}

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

#print axioms short_mass
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
