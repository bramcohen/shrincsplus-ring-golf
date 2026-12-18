import Uniform2754ChainRadiusProofAggregate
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
def rankDen := 65536 * Fintype.card Target
def copies (v : Status) (z : Run) : ℕ :=
  if z=.dark then 65536 else (if v.live then 4096 else 1) * (z.atom 1).copies

def below (a : Target) (x : Masks.Mask) (z : Run) : ℕ :=
  ∑ i : Target, if Paths.offerAt 8 (z.atom 1) i ≤ testRank 8 a x then 1 else 0

def atomPrice (v : Status) (A D : Prop) (a : Target) (x : Masks.Mask) (z : Run) :=
  if Cohorts.gate v A D z then copies v z * below a x z else 0

theorem below_eq (a : Target) (x : Masks.Mask) (z : Run) :
    tested 8 a x z = (below a x z:ℚ)/Fintype.card Target := by
  unfold tested avg below Masks.ind
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  rfl

theorem atom_eq (v : Status) (A D : Prop) (a : Target) (x : Masks.Mask) (z : Run) :
    lineWeight v A D 1 8 a x z = (atomPrice v A D a x z:ℚ)/rankDen := by
  have eq : Cohorts.unitFee v z = (copies v z:ℚ)/65536 := by
    unfold Cohorts.unitFee copies
    split_ifs <;> push_cast <;> ring
  rw [lineWeight,eq,below_eq,atomPrice,rankDen,Masks.ind]
  split <;> simp only [ite_self,mul_one,one_mul,zero_mul,Nat.cast_zero,zero_div,Nat.cast_mul,
    Nat.cast_ofNat,div_mul_div_comm]

def rawPair (v : Status) (u : ℕ) (A D : Prop) (a : Target) (x : Masks.Mask) : ℕ × ℕ :=
  (∑ z ∈ (Paired.menu v u 8).toFinset, if Cohorts.still v z then 0 else atomPrice v A D a x z,
   ∑ z ∈ (Paired.menu v u 8).toFinset, if Cohorts.still v z then atomPrice v A D a x z else 0)

theorem pair_eq (v : Status) (u : ℕ) (A D : Prop) (a : Target) (x : Masks.Mask) :
    linearPair v u 8 (lineWeight v A D 1 8 a x) = scaled rankDen (rawPair v u A D a x) := by
  simp only [linearPair,scaled,rawPair,Nat.cast_sum,sum_div,atom_eq]
  congr 1 <;> refine sum_congr rfl fun i _ => ?_ <;> split <;> simp

def raw (u k total young : ℕ) (x : Masks.Mask) (a : Target) : Factors :=
  List.replicate k (rawPair .centered u False False a x) ++
  List.replicate (total-young) (rawPair .pending u True False a x) ++
  List.replicate young (rawPair .pending u True True a x)

theorem raw_eq (u k total young : ℕ) (x : Masks.Mask) (a : Target) :
    rankFactors u a x k total young = (raw u k total young x a).map (scaled rankDen) := by
  simp only [raw,rankFactors,List.map_append,List.map_replicate,pair_eq]

def base (u k total young : ℕ) := (∑ x : Masks.Mask,aggregate 1 (raw u k total young x)) + 1

theorem exactRaw (u k total young : ℕ) (v : Mask) (j : ℕ) :
    let b := base u k total young
    rankPrice u v k total young j =
      (∑ x : Masks.Mask,orientation v x *
        ((read b (aggregate b (raw u k total young x)) (k+(total-young)+young) j : ℚ) /
          (rankDen:ℚ)^(k+(total-young)+young))) / Fintype.card Target := by
  apply aggregateRank _ _ _ _ _ _ _ (raw_eq u k total young)
  intro x
  apply Nat.lt_succ_of_le
  exact single_le_sum (f:=fun y => aggregate 1 (raw u k total young y)) (fun _ _ => Nat.zero_le _) (mem_univ x)

#print axioms exactRaw
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
