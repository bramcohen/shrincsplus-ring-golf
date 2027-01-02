import Uniform2752LargeFirstReadSieveScale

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

open Uniform2752InteriorBandSieveUpperRef (extraRef)
open Uniform2752InteriorBandSieveShortRef (binKeys)
namespace Column

theorem short_sum (q r col h i : ℕ) :
    ∑ k ∈ keys i, (coefficient k : ℚ) * (columnPrices q r col h i).short k ≤
      scaled i (extraRef q r (capsOf q (FirstBooks.K q)) i h col) := by
  let L := binKeys.filter fun k => k.2.1.length == i && k.2.2.2.1 == col
  let f := fun k : BinKey => if i ≤ h then k.2.2.2.2 * k.2.2.1 * shortCell q r i h k else 0
  refine le_trans ?_ (scaled_mono i (sum_list L f))
  rw [scaled_sum]
  let F := fun k : BinKey => (coefficient k : ℚ) * (columnPrices q r col h i).short k
  have filter : ∑ k ∈ keys i, F k = ∑ k ∈ (keys i).filter (fun k => k.2.2.2.1 = col), F k := by
    symm
    refine sum_subset (filter_subset _ _) fun k hk out => ?_
    have ne : k.2.2.2.1 ≠ col := fun eq => out (mem_filter.mpr ⟨hk,eq⟩)
    simp [F,columnPrices,ne]
  change ∑ k ∈ keys i, F k ≤ _
  rw [filter]
  have eq : (keys i).filter (fun k => k.2.2.2.1 = col) = L.toFinset := by
    ext k
    simp [keys,L,and_assoc]
  rw [eq]
  refine sum_le_sum fun k _ => ?_
  unfold F
  simp only [columnPrices]
  split
  next ok =>
    simp only [f,if_pos ok.2.2,scaled,coefficient,Nat.cast_mul]
    ring_nf
    exact le_rfl
  rw [mul_zero]
  unfold scaled
  positivity

theorem short_zero (q r col h i : ℕ) (hi : 5 < i) :
    ∑ k ∈ keys i, (coefficient k : ℚ) * (columnPrices q r col h i).short k = 0 := by
  simp [columnPrices,not_le.mpr hi]

#print axioms short_sum
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
