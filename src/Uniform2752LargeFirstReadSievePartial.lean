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

open Uniform2752InteriorBandSieveUpperRef (partialRef)
open Uniform2752InteriorBandSieveExtraGroup (foldl_max_le)
open Uniform2752InteriorBandSieveBinsRef (gapList)
namespace Column

theorem gap_limit (m e : ℕ) : maxGap m e ≤ 128 := by
  rw [maxGap,foldl_max_le]
  refine ⟨Nat.zero_le _,fun g hg => ?_⟩
  exact Nat.le_of_lt_succ (List.mem_range.mp (List.mem_filter.mp hg).1)

def subtotal (r col h i : ℕ) (p : ℕ × ℕ) :=
  ∑ l ∈ range 129, longCell r i h p.1 p.2 l * row i p.1 p.2 l col

theorem partial_eq (r col h i : ℕ) :
    partialRef 29 r (capsOf 29 Q29.K) i (h-min i CUT) col =
      ∑ p ∈ range 34 ×ˢ range 3, subtotal r col h i p := by
  rw [partialRef,range_sum,sum_product]
  refine sum_congr rfl fun m _ => ?_
  rw [range_sum]
  refine sum_congr rfl fun e _ => ?_
  let P := profilesFor 29 r (capsOf 29 Q29.K) m e
  by_cases empty : P.isEmpty = true
  · unfold P at empty
    simp [subtotal,longCell,empty]
  simp only [subtotal,longCell,show (profilesFor 29 r (capsOf 29 Q29.K) m e).isEmpty ≠ true from empty,
    range_sum]
  rfl

#print axioms partial_eq
end Column
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
