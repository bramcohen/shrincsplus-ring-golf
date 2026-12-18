import Uniform2754ChainWarmProofTraceSleep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Assignment
def coeff : List Packet → ℕ → ℕ
  | [],a => if a=0 then 1 else 0
  | x::L,a => ∑ i ∈ range (x.1+1),
      if i ≤ a then x.1.choose i * x.2^i * coeff L (a-i) else 0

theorem factorEq (L : List Packet) (a : ℕ) : factor L a = (coeff L a:ℚ) / 2048^a := by
  induction L generalizing a with
  | nil =>
    by_cases h : a=0
    · simp [factor,categoryList,Assignment.aggregate,coeff,h]
    simp [factor,categoryList,Assignment.aggregate,coeff,h,Ne.symm h]
  | cons x L ih =>
    rw [coeff,Nat.cast_sum,sum_div]
    simp only [factor,categoryList,List.map_cons,Assignment.aggregate,Assignment.category]
    apply sum_congr rfl
    intro i hi
    by_cases h : i ≤ a
    · have e : (fun j (_ : ℕ) => if i+j=a then (1:ℚ) else 0) =
          (fun j (_ : ℕ) => if j=a-i then 1 else 0) := by
        funext j k
        simp only [show i+j=a ↔ j=a-i by omega]
      rw [if_pos h]
      rw [e]
      have he := ih (a-i)
      unfold factor categoryList at he
      rw [he,show (2048:ℚ)^a = 2048^i * 2048^(a-i) by rw [←pow_add,Nat.add_sub_of_le h]]
      push_cast
      rw [div_pow]
      ring
    have e : (fun j (_ : ℕ) => if i+j=a then (1:ℚ) else 0) =
          (fun _ (_ : ℕ) => 0 * (1:ℚ)) := by
      funext j k
      simp [show i+j≠a by omega]
    rw [if_neg h]
    rw [e,PhysicalSum.ChainRim.aggregateMul]
    simp

#print axioms factorEq
