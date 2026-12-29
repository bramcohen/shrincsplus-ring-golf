import Uniform2752InteriorBandAgeMass
import Uniform2752InteriorBandLevels

/-! Assemble seven explicit levels and the saturated last level.
The binomial normalization cancels the split of named heads. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family
open Finset BandSites Columns Large RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev AgeRates := ℕ → (i : ℕ) → ByAge i

def ageQuote (d : Menu) (r : AgeRates) (i l : ℕ) :=
  mass d i (r (min 7 (i+l)) i) / (Nat.choose (i+l) i : ℚ)

def ageScale (r : AgeRates) (i l : ℕ) : ByAge i :=
  fun R g => r (min 7 (i+l)) i R g * (26^(i+l) / (Nat.choose (i+l) i : ℚ))

theorem age_cap (d : Menu) (r : AgeRates) (b : ℕ) (fee : ℚ)
    (bd : ∀ S ∈ d.sets, d.count S ≤ b)
    (pos : ∀ j ≤ 7, ∀ i ≤ b, ∀ R ∈ (d.picks i).image restOf, ∀ g, 0 ≤ r j i R g)
    (cap : ∀ j ≤ 7, ∑ i ∈ range (b+1), mass d i (r j i) ≤ fee) (n : ℕ) :
    Model.binSum (ageQuote d r) n ≤ fee := by
  let j := min 7 n
  have hj : j ≤ 7 := min_le_left _ _
  have eq : Model.binSum (ageQuote d r) n = ∑ i ∈ range (n+1), mass d i (r j i) := by
    refine sum_congr rfl fun i hi => ?_
    have le : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    have cp : 0 < (Nat.choose n i : ℚ) := by exact_mod_cast Nat.choose_pos le
    rw [ageQuote,Nat.add_sub_of_le le,mul_div_cancel₀ _ cp.ne']
  rw [eq]
  refine le_trans ?_ (cap j hj)
  by_cases le : n ≤ b
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i hi _ => mass_nn d i _ (pos j hj i (Nat.le_of_lt_succ (mem_range.mp hi))))
  refine le_of_eq (sum_subset (range_mono (by omega)) ?_).symm
  intro i _ hi
  have gt : b < i := by simp only [mem_range] at hi; omega
  simp [mass,no_picks d bd gt]

theorem age_normalize {ι : Type} (g : Family ι) (w : Target)
    (K W : Finset ι) (sub : W ⊆ K) (d : Menu) (r : AgeRates) :
    ageQuote d r W.card (K \ W).card * ∏ y ∈ K, g.allowance w y =
      mass d W.card (ageScale r W.card (K \ W).card) * ∏ y ∈ K, rate (g.layout w) y := by
  have eq (y : ι) : g.allowance w y = 26 * rate (g.layout w) y := by
    unfold allowance rate
    rw [mul_div_assoc]
    rfl
  simp_rw [eq]
  have size : W.card + (K \ W).card = K.card := by
    rw [add_comm,card_sdiff_add_card_eq_card sub]
  unfold ageScale
  rw [prod_mul_distrib,prod_const,ageQuote,mass_scale,size]
  ring

#print axioms age_cap
#print axioms age_normalize
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family
