import Uniform2752LargeFirstReadSievePartial

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveShortRef (capsOf BinKey menuOf)
open Uniform2752InteriorBandSieveBinsRef (maxGap)
open Uniform2752InteriorBandSieveUpperRef (SCALE CUT Tail levels profilesFor bestAt bestZero mxOf)
open Small.FirstBooks Reentry.LargePort.FirstCover

open Uniform2752InteriorBandSieveUpperRef (partialRef)
namespace Column

theorem long_subtotal (q r col h i : ℕ) (p : ℕ × ℕ) :
    longBill i (columnPrices q r col h i).long (p.1,p.2,col) ≤
      scaled i (subtotal q r col h i p) := by
  unfold longBill subtotal
  rw [scaled_sum]
  have sub : range (maxGap p.1 p.2 + 1) ⊆ range 129 :=
    range_mono (Nat.succ_le_succ (gap_limit _ _))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by
    unfold scaled
    positivity))
  refine sum_le_sum fun l _ => ?_
  simp only [columnPrices]
  split
  · rw [scaled,Nat.cast_mul]
    exact le_of_eq (by ring)
  rw [mul_zero]
  unfold scaled
  positivity

theorem long_sum (q r col h i : ℕ) :
    ∑ k ∈ domain (min q 33) i, longBill i (columnPrices q r col h i).long k ≤
      scaled i (partialRef q r (capsOf q (FirstBooks.K q)) i (h-min i CUT) col) := by
  let F := longBill i (columnPrices q r col h i).long
  let J := (domain (min q 33) i).filter fun k => k.2.2 = col
  let project := fun k : GroupKey => (k.1,k.2.1)
  have filter : ∑ k ∈ domain (min q 33) i, F k = ∑ k ∈ J, F k := by
    symm
    refine sum_subset (filter_subset _ _) fun k hk out => ?_
    have ne : k.2.2 ≠ col := fun eq => out (mem_filter.mpr ⟨hk,eq⟩)
    simp [F,longBill,columnPrices,ne]
  have sub : J.image project ⊆ range 34 ×ˢ range 3 := by
    intro p hp
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hp
    have d := mem_product.mp (mem_filter.mp (mem_filter.mp hk).1).1
    exact mem_product.mpr ⟨mem_range.mpr (by have := (mem_Icc.mp d.1).2; omega),
      (mem_product.mp d.2).1⟩
  have inj : Set.InjOn project (↑J : Set GroupKey) := by
    intro k hk l hl eq
    obtain ⟨a,b⟩ := Prod.mk.inj eq
    exact Prod.ext a (Prod.ext b ((mem_filter.mp hk).2.trans (mem_filter.mp hl).2.symm))
  change ∑ k ∈ domain (min q 33) i, F k ≤ _
  rw [filter,partial_eq,scaled_sum]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by
    unfold scaled
    positivity))
  rw [sum_image inj]
  refine sum_le_sum fun k hk => ?_
  have eq : k = (k.1,k.2.1,col) :=
    Prod.ext rfl (Prod.ext rfl (mem_filter.mp hk).2)
  exact (congrArg F eq).le.trans (long_subtotal q r col h i (project k))

theorem long_zero (q r col h i : ℕ) (hi : h < min i CUT) :
    ∑ k ∈ domain (min q 33) i, longBill i (columnPrices q r col h i).long k = 0 := by
  simp [longBill,columnPrices,not_le.mpr hi]

#print axioms long_sum
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
