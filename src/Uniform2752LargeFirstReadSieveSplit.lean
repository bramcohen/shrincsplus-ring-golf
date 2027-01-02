import Uniform2752LargeFirstReadSieveItem
import Uniform2752LargeFirstReadSieveFront
import Uniform2752LargeFirstReadSievePurchase
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

namespace Column
variable {i : ℕ}

/-- The age-by-age estimate uses only a coordinate sum for each named head.
The price here already includes the choice of which heads were large. -/
theorem by_age (q : ℕ) (d : Menu) (r col h : ℕ) (valid : Supported d (min q 33))
    (price : Finset Arc → ℚ)
    (pay : ∀ p ∈ d.picks i,
      price p.1 ≤ (columnPrices q r col h i).rate (restOf p) (code p).1)
    (edge : Fin i → Fin 3 → Fin 33 → ℚ) (u : Fin i → ℚ)
    (nn : ∀ j a x, 0 ≤ edge j a x) (un : ∀ j, 0 ≤ u j)
    (cap : ∀ j a, ∑ x, edge j a x ≤ units a * u j) :
    ∑ p ∈ d.picks i, (∏ j, edge j (age (p.2 j)) (p.2 j).2) * price p.1 ≤
      (columnPrices q r col h i).bill * ∏ j, u j := by
  let b := columnPrices q r col h i
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (b.paid valid)
    (prod_nonneg fun j _ => un j))
  have map : ∀ p ∈ d.picks i, restOf p ∈ (d.picks i).image restOf :=
    fun p hp => mem_image_of_mem _ hp
  rw [← sum_fiberwise_of_maps_to map,mass,sum_mul]
  refine sum_le_sum fun R hr => ?_
  refine completion_bound (R := R) ((d.picks i).filter fun p => restOf p = R)
    ?_ (b.rate R) (b.nn valid hr) (fun p => price p.1) ?_ edge u nn cap
  · intro p hp
    obtain ⟨mem,rfl⟩ := mem_filter.mp hp
    exact (d.valid mem).2
  intro p hp
  obtain ⟨mem,rfl⟩ := mem_filter.mp hp
  exact pay p mem

end Column
end
noncomputable section
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

namespace Column

structure Listed (q : ℕ) (d : Menu) (r col : ℕ) (xs : Finset Arc → List Arc) : Prop where
  valid : Supported d (min q 33)
  sets : ∀ S ∈ d.sets, (xs S).toFinset = S
  nodup : ∀ S ∈ d.sets, (xs S).Nodup
  live : ∀ S ∈ d.sets, (xs S).length + (firstPlan q r).len (xs S) ≤ q
  column : ∀ S ∈ d.sets, Profile.col S = col

variable {q : ℕ} {d : Menu} {r col i : ℕ} {xs : Finset Arc → List Arc}

theorem Listed.paid (lo : 29 ≤ q) (hiq : q ≤ 45) (a : Listed q d r col xs)
    (z : ℕ) (p : Pick i) (hp : p ∈ d.picks i) :
    (Nat.choose (i+z) i : ℚ) * purchase q (xs p.1) r z / 26^(i+z) ≤
      (columnPrices q r col (min 7 (i+z)) i).rate (restOf p) (code p).1 := by
  obtain ⟨hs,del⟩ := d.valid hp
  by_cases small : z ≤ (firstPlan q r).len (xs p.1)
  case neg =>
    rw [purchase_zero (not_le.mp small),mul_zero,zero_div]
    let b := columnPrices q r col (min 7 (i+z)) i
    exact b.nn a.valid (mem_image_of_mem _ hp) _
  rw [purchase_eq i small]
  have v : Profile.Valid (xs p.1).toFinset := by rw [a.sets _ hs]; exact a.valid.valid _ hs
  have skip : ¬ ((xs p.1).toFinset.card = 3 ∧ (missing (xs p.1).toFinset).card = 0) := by
    rw [a.sets _ hs]
    exact a.valid.skip _ hs
  have cut : Deletes (restOf p) ((xs p.1).toFinset,p.2) := by
    rw [a.sets _ hs]
    exact del
  have result := column_item lo hiq v (a.nodup _ hs) (a.live _ hs) skip small cut
  have eq : Profile.col (xs p.1).toFinset = col := by rw [a.sets _ hs,a.column _ hs]
  rw [eq] at result
  exact result

end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
