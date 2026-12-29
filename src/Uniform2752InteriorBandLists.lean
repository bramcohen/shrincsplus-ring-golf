import Uniform2752InteriorBandPhysicalList

/-! One family of ordered small lists attached to a fixed large set.
Each list has the same large interior donors. The coefficient cap
includes the falling price and all direct surcharges. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset RootElim BandSites Columns
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {ι : Type} [Fintype ι] {L : Layout ι} {a : ι → ℚ} {H : Slot → ℚ} {P : ι → ℚ}

structure Lists (ι : Type) where
  k : ℕ
  G : Finset ℤ
  F : Finset (Fin k → Marker)
  mon : (Fin k → Marker) → Finset ι
  donors : Finset ι
  scale : ℚ
  scale0 : 0 ≤ scale

namespace Lists
variable (d : Lists ι)

def price (l : ℕ) : ℚ :=
  d.scale * ((d.k.descFactorial l : ℚ) * ((3 * d.G.card : ℚ)^(d.k-l) * (3 * 1024)^l))

def group := d.F.image d.mon

structure Fits (L : Layout ι) (w : Target) (early : L.first.val ≤ 27)
    (T D : Finset ι) (cost : Finset ι → ℚ) : Prop where
  fixed : ∀ p ∈ d.F, (d.mon p \ T) \ D = d.donors
  charge : ∀ p ∈ d.F, cost (d.mon p) ≤ d.scale * ∏ j, weight d.G (p j)
  sites : ∀ p ∈ d.F, ∃ v : ((d.mon p \ T) ∩ D : Finset ι) ↪ Fin d.k,
    ∀ j : ((d.mon p \ T) ∩ D : Finset ι),
      let x := p (v j)
      (0 < x.2.val ∧ x.2.val < 2^(age x).val) ∧
        L.atSite j = w.first L.first early (age x) x.2.val

theorem nonneg (h : L.model.Hyp H P) (a1 : ∀ i, 1 ≤ a i) (m K : Finset ι) :
    0 ≤ L.model.residual a m K :=
  sum_nonneg fun _ _ => prod_nonneg fun _ _ => Model.reduced_nonneg h a1 _ _

omit [Fintype ι] in
theorem image_le (f : Finset ι → ℚ) (pos : ∀ m, 0 ≤ f m) :
    ∑ m ∈ d.group, f m ≤ ∑ p ∈ d.F, f (d.mon p) := by
  have map : ∀ p ∈ d.F, d.mon p ∈ d.group := fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to map]
  refine sum_le_sum fun m hm => ?_
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hm
  exact single_le_sum (f := fun q => f (d.mon q)) (fun _ _ => pos _) (mem_filter.mpr ⟨hp,rfl⟩)

theorem bound (h : L.model.Hyp H P) (a1 : ∀ i, 1 ≤ a i) (W U : Finset ι)
    (w : Target) (early : L.first.val ≤ 27)
    (real : ∀ y ∈ U, w.Realizes L.first (L.atSite y))
    (T D : Finset ι) (cost : Finset ι → ℚ) (c0 : ∀ m, 0 ≤ cost m)
    (fit : d.Fits L w early T D cost) :
    ∑ m ∈ d.group, cost m * (L.model.residual a ((m \ T) \ D) W *
      L.model.residual a ((m \ T) ∩ D) U) ≤
    (L.model.residual a d.donors W * d.price U.card) *
      ∏ y ∈ U, rho ((L.atSite y).role.date-L.first.val) / 2048 := by
  let m := fun p => (d.mon p \ T) ∩ D
  have small := physical_bound h a1 w early real d.G d.F m fit.sites
  have large := nonneg h a1 d.donors W
  refine le_trans (d.image_le _ (fun _ =>
    mul_nonneg (c0 _) (mul_nonneg (nonneg h a1 _ _) (nonneg h a1 _ _)))) ?_
  have total := mul_le_mul_of_nonneg_left small (mul_nonneg large d.scale0)
  unfold price
  simp only [mul_assoc] at total ⊢
  refine le_trans ?_ total
  simp only [mul_sum]
  refine sum_le_sum fun p hp => ?_
  rw [fit.fixed p hp]
  refine (mul_le_mul_of_nonneg_right (fit.charge p hp) (mul_nonneg large (nonneg h a1 _ _))).trans ?_
  unfold m
  exact le_of_eq (by ring)

#print axioms bound
end Lists
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
