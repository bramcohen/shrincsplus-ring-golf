import Uniform2754ChainRadiusProofPoly
import Alias29Radix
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
abbrev Factors := List (ℕ × ℕ)
def value (b : ℕ) (L : Factors) := (L.map fun a => a.1+a.2*b).prod
def digits : Factors → ℕ → ℕ
  | [], i => if i=0 then 1 else 0
  | a::L, i => a.1 * digits L i + if i=0 then 0 else a.2 * digits L (i-1)

theorem beyond (L : Factors) (i : ℕ) (big : L.length < i) : digits L i = 0 := by
  induction L generalizing i with
  | nil => simp [digits,show i ≠ 0 by simpa using big.ne']
  | cons a L ih =>
    rw [List.length_cons] at big
    rw [digits,if_neg (by omega : i≠0),ih _ (by omega),ih _ (by omega)]
    ring

theorem value_eq (b : ℕ) (L : Factors) : value b L = _root_.Alias29.Radix.encode b (L.length+1) (digits L) := by
  induction L with
  | nil => simp [value,_root_.Alias29.Radix.encode,digits]
  | cons a L ih =>
    rw [show value b (a::L) = (a.1+a.2*b)*value b L by simp [value],ih,List.length_cons,add_mul]
    unfold _root_.Alias29.Radix.encode
    simp only [digits,add_mul,sum_add_distrib]
    congr 1
    · conv_rhs => rw [sum_range_succ]
      rw [beyond L (L.length+1) (by omega),mul_zero,zero_mul,add_zero,mul_sum]
      exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    conv_rhs => rw [sum_range_succ']
    rw [if_pos rfl,zero_mul,add_zero,mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [if_neg (Nat.succ_ne_zero _),Nat.add_sub_cancel,pow_succ]
    ring

theorem unpack_eq (b : ℕ) (L : Factors) (small : value 1 L < b) (j : ℕ) (hj : j ≤ L.length) :
    _root_.Alias29.Radix.unpack b (value b L) j = digits L j := by
  rw [value_eq]
  apply _root_.Alias29.Radix.extract b (by omega) _ _ _ _ (by omega)
  intro i hi
  apply lt_of_le_of_lt _ small
  rw [value_eq,_root_.Alias29.Radix.encode]
  simp only [one_pow,mul_one]
  exact single_le_sum (f:=digits L) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)

def scaled (d : ℕ) (a : ℕ × ℕ) : ℚ × ℚ := (a.1/(d:ℚ),a.2/(d:ℚ))

theorem scaled_eq (d : ℕ) (L : Factors) (j : ℕ) :
    Assignment.coeff (L.map (scaled d)) j = digits L j / (d:ℚ)^L.length := by
  induction L generalizing j with
  | nil => simp [Assignment.coeff,digits]
  | cons a L ih =>
    rw [List.map_cons,Assignment.coeff,digits,ih,List.length_cons,pow_succ']
    simp only [scaled,Nat.cast_add,Nat.cast_mul]
    split <;> simp [ih,div_mul_div_comm,←add_div]

#print axioms scaled_eq
#print axioms unpack_eq
end RankPacking
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
