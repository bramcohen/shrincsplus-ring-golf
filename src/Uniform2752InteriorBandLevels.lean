import Uniform2752InteriorBandSievePayment

/-! The last level covers every total of at least seven named heads.
Rows include the binomial choice and one divisor 26 per head. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family
open Finset Large RootElim
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev Rates := ℕ → ℕ → Finset Arc → ℕ → ℚ

def level (r : Rates) (i l : ℕ) (R : Finset Arc) (s : ℕ) :=
  r (min 7 (i+l)) i R s * 26^(i+l) / (Nat.choose (i+l) i : ℚ)

def row (d : Menu) (r : Rates) (h i : ℕ) :=
  ∑ R ∈ (d.picks i).image restOf, bins (r h i R) i 0

theorem choose_level (d : Menu) (r : Rates) (i l : ℕ) :
    (Nat.choose (i+l) i : ℚ) * quote d (level r) i l = row d r (min 7 (i+l)) i := by
  have pos : 0 < (Nat.choose (i+l) i : ℚ) := by
    exact_mod_cast Nat.choose_pos (by omega : i ≤ i+l)
  unfold quote row
  rw [sum_div,mul_sum]
  refine sum_congr rfl fun R _ => ?_
  rw [bins_eq,bins_eq,sum_div,mul_sum]
  refine sum_congr rfl fun g _ => ?_
  unfold level
  field_simp

theorem row_nonneg {d : Menu} {r : Rates} {h i : ℕ}
    (pos : ∀ R ∈ (d.picks i).image restOf, ∀ s, 0 ≤ r h i R s) :
    0 ≤ row d r h i := by
  refine sum_nonneg fun R hr => ?_
  rw [bins_eq]
  refine sum_nonneg fun g _ => mul_nonneg (prod_nonneg fun j _ => ?_) (pos R hr _)
  exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))

theorem no_picks (d : Menu) {b i : ℕ} (bd : ∀ S ∈ d.sets, d.count S ≤ b)
    (hi : b < i) : d.picks i = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨S,hS,hp⟩ := mem_biUnion.mp hp
  obtain ⟨e,_⟩ := mem_image.mp hp
  have le : i ≤ d.count S := by simpa using Fintype.card_le_of_embedding e
  exact hi.not_ge (le.trans (bd S hS))

theorem levels_bound (d : Menu) (r : Rates) (b : ℕ) (fee : ℚ)
    (bd : ∀ S ∈ d.sets, d.count S ≤ b)
    (pos : ∀ h ≤ 7, ∀ i, ∀ R ∈ (d.picks i).image restOf, ∀ s, 0 ≤ r h i R s)
    (cap : ∀ h ≤ 7, ∑ i ∈ range (b+1), row d r h i ≤ fee) (n : ℕ) :
    Model.binSum (quote d (level r)) n ≤ fee := by
  let h := min 7 n
  have h7 : h ≤ 7 := min_le_left _ _
  have eq : Model.binSum (quote d (level r)) n = ∑ i ∈ range (n+1), row d r h i := by
    refine sum_congr rfl fun i hi => ?_
    have e : i+(n-i) = n := by have := mem_range.mp hi; omega
    simpa only [e,h] using choose_level d r i (n-i)
  rw [eq]
  refine le_trans ?_ (cap h h7)
  by_cases le : n ≤ b
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i _ _ => row_nonneg (pos h h7 i))
  refine le_of_eq (sum_subset (range_mono (by omega)) ?_).symm
  intro i _ hi
  have gt : b < i := by simp only [mem_range] at hi; omega
  simp [row,no_picks d bd gt]

#print axioms levels_bound
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Family
