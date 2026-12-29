import Uniform2752InteriorBandMenu

/-! Short completions can distinguish ordered age choices with
the same erased width. Keep the ages until the menu maximum. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset BandSites Columns
open scoped Classical
noncomputable section
set_option autoImplicit false

abbrev ByAge (n : ℕ) := Finset Arc → (Fin n → Fin 3) → ℚ

def mass (d : Menu) (n : ℕ) (f : ByAge n) :=
  ∑ R ∈ (d.picks n).image restOf, ∑ g : Fin n → Fin 3, (∏ i, units (g i)) * f R g

theorem mass_nn (d : Menu) (n : ℕ) (f : ByAge n)
    (pos : ∀ R ∈ (d.picks n).image restOf, ∀ g, 0 ≤ f R g) :
    0 ≤ mass d n f := by
  refine sum_nonneg fun R hr => sum_nonneg fun g _ => mul_nonneg
    (prod_nonneg fun j _ => ?_) (pos R hr g)
  exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))

theorem mass_scale (d : Menu) (n : ℕ) (f : ByAge n) (c : ℚ) :
    mass d n (fun R g => f R g * c) = mass d n f * c := by
  simp only [mass,sum_mul,mul_assoc]

theorem mass_gap (d : Menu) (n : ℕ) (f : Finset Arc → ℕ → ℚ) :
    mass d n (fun R g => f R (min 128 (∑ i, span (g i)))) =
      ∑ R ∈ (d.picks n).image restOf, bins (f R) n 0 := by
  simp only [mass,bins_eq,zero_add]

theorem Menu.by_age {n : ℕ} (d : Menu) (w : Target) (t : Slot) (early : t.val ≤ 27)
    (b : Fin n → Site) (real : ∀ i, w.Realizes t (b i))
    (f : ByAge n) (f0 : ∀ R ∈ (d.picks n).image restOf, ∀ g, 0 ≤ f R g)
    (price : Finset Arc → ℚ)
    (pay : ∀ p ∈ d.picks n, price p.1 ≤ f (restOf p) (code p).1) :
    ∑ p ∈ d.picks n, (∏ i, tailCost w t early (b i) (p.2 i)) * price p.1 ≤
      mass d n f * ∏ i, rho ((b i).role.date-t.val) / 2048 := by
  have map : ∀ p ∈ d.picks n, restOf p ∈ (d.picks n).image restOf :=
    fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to map,mass,sum_mul]
  refine sum_le_sum fun R hr => ?_
  let edge := fun (i : Fin n) (a : Fin 3) (x : Fin 33) =>
    w.charge t early (b i) ⟨3+a.val,by omega⟩ x.val (1/2048)
  refine le_trans ?_ (completion_bound (R := R) ((d.picks n).filter fun p => restOf p = R)
    ?_ (f R) (f0 R hr) (fun p => price p.1) ?_ edge
    (fun i => rho ((b i).role.date-t.val) / 2048)
    (fun _ _ _ => Target.charge_nonneg _ _ _ _ _ _ (by norm_num)) ?_)
  · exact le_of_eq (sum_congr rfl fun p hp => congrArg (· * price p.1)
      (prod_congr rfl fun i _ => tail_eq w t early (b i) ((d.valid (mem_filter.mp hp).1).2.inside i)))
  · intro p hp
    obtain ⟨mem,rfl⟩ := mem_filter.mp hp
    exact (d.valid mem).2
  · intro p hp
    obtain ⟨mem,rfl⟩ := mem_filter.mp hp
    exact pay p mem
  intro i a
  simpa only [edge,Target.intensity,mul_one_div] using! w.large_column t early
    (b i) a (c := 1/2048) (by norm_num) (real i)

#print axioms Menu.by_age
#print axioms mass_gap
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
