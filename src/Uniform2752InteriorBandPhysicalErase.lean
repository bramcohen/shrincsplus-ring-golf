import Uniform2752InteriorBandEraseBound
import Uniform2752InteriorBandTargetColumns

/-! Sum the large interior payments over the surviving sets after
deleting the prescribed donors in destination order. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
open Finset BandSites Columns
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {n : ℕ}

def restOf (p : Pick n) := p.1 \ univ.image p.2

def tailSite (w : Target) (t : Slot) (early : t.val ≤ 27) (x : Arc) :=
  w.first t early ⟨x.1.val,by omega⟩ x.2.val

def tailCost (w : Target) (t : Slot) (early : t.val ≤ 27) (b : Site) (x : Arc) :=
  excess (tailSite w t early x) b / 2048

theorem tail_eq (w : Target) (t : Slot) (early : t.val ≤ 27) (b : Site)
    {x : Arc} (hx : interior x) :
    tailCost w t early b x =
      w.charge t early b ⟨3+(age x).val,by omega⟩ x.2.val (1/2048) := by
  have e : (⟨3+(age x).val,by omega⟩ : Fin 9) = ⟨x.1.val,by omega⟩ := by
    apply Fin.ext
    have le := hx.1
    simp only [age]
    omega
  unfold tailCost tailSite Target.charge
  rw [e,if_pos hx.2,mul_one_div]

theorem physical_erase (w : Target) (t : Slot) (early : t.val ≤ 27) (b : Fin n → Site)
    (real : ∀ i, w.Realizes t (b i)) (F : Finset (Pick n))
    (ok : ∀ p ∈ F, Deletes (restOf p) p)
    (f : Finset Arc → ℕ → ℚ) (f0 : ∀ R ∈ F.image restOf, ∀ s, 0 ≤ f R s)
    (price : Finset Arc → ℚ)
    (pay : ∀ p ∈ F, ∀ s ≤ 128, (n = 0 → s = 0) →
      (missing (restOf p)).card - s ≤ (missing p.1).card → price p.1 ≤ f (restOf p) s) :
    ∑ p ∈ F, (∏ i, tailCost w t early (b i) (p.2 i)) * price p.1 ≤
      (∑ R ∈ F.image restOf, bins (f R) n 0) *
        ∏ i, rho ((b i).role.date-t.val) / 2048 := by
  have map : ∀ p ∈ F, restOf p ∈ F.image restOf := fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to map,sum_mul]
  refine sum_le_sum fun R hr => ?_
  let edge := fun (i : Fin n) (a : Fin 3) (x : Fin 33) =>
    w.charge t early (b i) ⟨3+a.val,by omega⟩ x.val (1/2048)
  refine le_trans ?_ (erase_bound (R := R) (F.filter fun p => restOf p = R) ?_ (f R) (f0 R hr)
    (fun p => price p.1) ?_ edge (fun i => rho ((b i).role.date-t.val) / 2048)
    (fun _ _ _ => Target.charge_nonneg _ _ _ _ _ _ (by norm_num)) ?_)
  · exact le_of_eq (sum_congr rfl fun p hp => congrArg (· * price p.1)
      (prod_congr rfl fun i _ => tail_eq w t early (b i) ((ok p (mem_filter.mp hp).1).inside i)))
  · intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    rw [← eq]
    exact ok p mem
  · intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    rw [← eq]
    exact pay p mem
  intro i a
  simpa only [edge,Target.intensity,mul_one_div] using! w.large_column t early
    (b i) a (c := 1/2048) (by norm_num) (real i)

#print axioms physical_erase
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large
