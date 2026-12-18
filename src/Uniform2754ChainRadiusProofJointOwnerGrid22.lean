import Uniform2754ChainRadiusProofJointDegreeFlow22
import Uniform2754ChainRadiusProofJointOwner22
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

namespace LatePair
namespace Joint
open Paired.Duty
set_option maxRecDepth 32000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1500000

def gridUnit := 1000000*2^320

def gridWord (W : FullGrid) (m : Mask) (b s A : ℕ) : OwnerFee :=
  fun p t bit D k => if D ≤ 1 then 0 else
    W b s p D (if bit then t else t-1) (A-t-k) * dScale D m

def ownedCell (W : FullGrid) (freq : Code → ℕ) (m : Mask) (s : ℕ) :=
  let b := mass freq (fun _ => 1)
  let A := mass freq (fun c => c.2.2.2)
  if s+b ≤ 22 then ownerPrice b A freq (gridWord W m b s A) else 0

theorem ownedQuote (W : FullGrid) (freq : Code → ℕ) (m : Mask) (t s : ℕ) :
    degreeQuote W freq m t s ≤ (ownedCell W freq m s:ℚ) / gridUnit := by
  simp only [degreeQuote, ownedCell]
  split
  · refine ownerPriceBound _ _ _ _ _ _ ?_
    intro p t bit D k
    simp only [degreePrice,gridWord,gridUnit]
    split <;> simp
  simp

def gridTotal (W : FullGrid) (freq : Code → ℕ) (k : ℕ) (L : Bool → ℕ) (v : Bool) :=
  ∑ m ∈ Paired.Duty.selected 0 false false,∑ s ∈ range (populationSize k L + 1),
    unitCoeff 16 7 k L ∅ v m s * ownedCell W freq m s

def gridScale (k : ℕ) (L : Bool → ℕ) := gridUnit * 23120^(populationSize k L + 1)

theorem gridSum (W : FullGrid) (freq : Code → ℕ) (k : ℕ) (L : Bool → ℕ) (v : Bool) (t : ℕ) :
    (∑ m ∈ Paired.Duty.selected 0 false false,
      Paired.ticketPrice 16 7 k L ∅ v m (degreeQuote W freq m t)) ≤
        (gridTotal W freq k L v:ℚ) / gridScale k L := by
  have d : commonUnit 7 k L = (23120:ℚ)^(populationSize k L + 1) := by
    unfold commonUnit
    rw [show Paths.radix 7=1445 by decide]
    rw [pow_succ]
    push_cast
    rw [show (23120:ℚ)=16*1445 by norm_num,mul_pow]
    ring
  simp only [Paired.unitEq,d,gridTotal,gridScale,Nat.cast_mul,Nat.cast_sum,Nat.cast_pow,
    Nat.cast_ofNat,div_mul_eq_div_div,sum_div]
  refine sum_le_sum fun m _ => sum_le_sum fun s _ => ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (ownedQuote W freq m t s) (Nat.cast_nonneg _)
#print axioms gridSum
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
