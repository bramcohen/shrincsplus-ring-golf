import Uniform2754ChainRadiusProofPack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace RankPacking
open _root_.Alias29.Radix
variable {A : Type} [Fintype A]

def aggregate (b : ℕ) (L : A → Factors) := ∑ a,value b (L a)

theorem aggregate_eq (b l : ℕ) (L : A → Factors) (len : ∀ a,(L a).length=l) :
    aggregate b L = _root_.Alias29.Radix.encode b (l+1) (fun i => ∑ a,digits (L a) i) := by
  unfold aggregate
  simp_rw [value_eq,len,_root_.Alias29.Radix.encode,sum_mul]
  rw [sum_comm]

def read (b z l j : ℕ) :=
  if j ≤ l then _root_.Alias29.Radix.unpack b z j else 0

theorem read_eq (b l : ℕ) (L : A → Factors) (len : ∀ a,(L a).length=l)
    (small : aggregate 1 L < b) (j : ℕ) :
    read b (aggregate b L) l j = ∑ a,digits (L a) j := by
  rw [read,aggregate_eq b l L len]
  split
  · apply _root_.Alias29.Radix.extract b (by omega) _ _ _ _ (by omega)
    intro i hi
    apply lt_of_le_of_lt _ small
    rw [aggregate_eq 1 l L len,_root_.Alias29.Radix.encode]
    simp only [one_pow,mul_one]
    exact single_le_sum (f:=fun j => ∑ a,digits (L a) j) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  · symm
    apply sum_eq_zero
    intro a _
    apply beyond
    rw [len];omega

abbrev Target := Fin (radix (8 : Fin 11).val)
theorem aggregateRank (u k total young b D : ℕ) (L : Masks.Mask → Target → Factors)
    (eq : ∀ x a,rankFactors u a x k total young = (L x a).map (scaled D))
    (safe : ∀ x,aggregate 1 (L x) < b) (v : Mask) (j : ℕ) :
    rankPrice u v k total young j =
      (∑ x : Masks.Mask,orientation v x *
        ((read b (aggregate b (L x)) (k+(total-young)+young) j : ℚ) /
          (D:ℚ)^(k+(total-young)+young))) / Fintype.card Target := by
  have len (x : Masks.Mask) (a : Target) : (L x a).length=k+(total-young)+young := by
    simpa only [rankFactors,List.length_append,List.length_replicate,List.length_map]
      using congrArg List.length (eq x a).symm
  rw [rankPriceExact,avg,sum_comm]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [read_eq _ _ _ (len x) (safe x),Nat.cast_sum,sum_div,mul_sum]
  exact sum_congr rfl fun a _ => by rw [eq,scaled_eq,len]

#print axioms aggregateRank
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
