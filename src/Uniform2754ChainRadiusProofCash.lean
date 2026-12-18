import Uniform2754ChainRadiusProofAtoms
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
def sign (v : Mask) (x : Masks.Mask) : ℤ :=
  ∏ i : Fin 4, if i ∈ v then if x i then 1 else 0 else if x i then -1 else 1

theorem sign_eq (v : Mask) (x : Masks.Mask) : (sign v x:ℚ) = orientation v x := by
  unfold sign orientation polarity
  rw [Int.cast_prod]
  exact prod_congr rfl fun i _ => by split_ifs <;> norm_num

def polynomial (b : ℕ) (z : ℕ × ℕ) := z.1+z.2*b

def batch (u k total young b : ℕ) (x : Masks.Mask) :=
  ∑ a : Target,
    polynomial b (rawPair .centered u False False a x)^k *
    polynomial b (rawPair .pending u True False a x)^(total-young) *
    polynomial b (rawPair .pending u True True a x)^young

theorem batch_eq (u k total young b : ℕ) (x : Masks.Mask) :
    batch u k total young b x = aggregate b (raw u k total young x) := by
  simp only [batch,aggregate,raw,value,polynomial,List.map_append,List.prod_append,
    List.map_replicate,List.prod_replicate]

def numerator (u k total young b : ℕ) (v : Mask) (j : ℕ) : ℤ :=
  ∑ x : Masks.Mask,sign v x * (read b (batch u k total young b x) (k+(total-young)+young) j : ℤ)

def denominator (k total young : ℕ) := rankDen^(k+(total-young)+young) * Fintype.card Target

theorem price_eq (u k total young b : ℕ) (v : Mask) (j : ℕ)
    (safe : ∀ x,batch u k total young 1 x < b) :
    rankPrice u v k total young j =
      (numerator u k total young b v j:ℚ) / denominator k total young := by
  simp_rw [batch_eq] at safe
  rw [aggregateRank u k total young b rankDen _ (raw_eq u k total young) safe, numerator,denominator,
      Int.cast_sum,Nat.cast_mul,Nat.cast_pow,←div_div]
  simp only [Int.cast_mul,sign_eq,Int.cast_natCast,batch_eq,←mul_div_assoc,←sum_div]

theorem payRank (u k total young b : ℕ) (v : Mask) (j scale price : ℕ)
    (safe : ∀ x,batch u k total young 1 x < b)
    (ok : numerator u k total young b v j * scale ≤ (price:ℤ) * denominator k total young) :
    rankPrice u v k total young j * scale ≤ (price:ℚ) := by
  have pos : 0 < denominator k total young := by
    unfold denominator rankDen
    have : 0 < Fintype.card Target := by rw [Fintype.card_fin];decide
    positivity
  rw [price_eq _ _ _ _ _ _ _ safe,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  exact_mod_cast ok

#print axioms payRank
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
