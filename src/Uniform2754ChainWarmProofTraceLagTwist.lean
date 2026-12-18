import Uniform2754ChainWarmProofTraceSleepNat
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

def twist : List Packet → ℕ → ℕ → ℕ
  | [],_,_ => 1
  | z::L,x,y => (z.2*x+y)^z.1 * twist L x y

theorem sizeCons (z : Packet) (L : List Packet) : size (z::L) = z.1 + size L := by
  simp only [size,List.map_cons,List.sum_cons]

theorem coeffZero (L : List Packet) (a : ℕ) (h : size L < a) : coeff L a = 0 := by
  induction L generalizing a with
  | nil =>
    have : a ≠ 0 := by omega
    simp [coeff,this]
  | cons z L ih =>
    rw [coeff]
    apply sum_eq_zero
    intro i hi
    rw [sizeCons] at h
    rw [mem_range] at hi
    split
    · rw [ih _ (by omega),mul_zero]
    rfl

theorem coeffSum (z : Packet) (L : List Packet) (F : ℕ → ℕ) :
    ∑ a ∈ range (size (z::L)+1), coeff (z::L) a * F a =
      ∑ i ∈ range (z.1+1), ∑ j ∈ range (size L+1),
        z.1.choose i*z.2^i*coeff L j * F (i+j) := by
  simp only [coeff,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  let A := (range (size (z::L)+1)).filter (fun a => i ≤ a ∧ a-i ≤ size L)
  rw [←sum_subset (show A ⊆ range (size (z::L)+1) from filter_subset _ _)]
  · refine sum_bij' (fun a _ => a-i) (fun j _ => i+j) ?_ ?_ ?_ ?_ ?_
    · intro a ha
      exact mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp ha).2.2)
    · intro j hj
      simp only [A,mem_filter,mem_range] at hi hj ⊢
      rw [sizeCons]
      omega
    · intro a ha
      exact Nat.add_sub_of_le (mem_filter.mp ha).2.1
    · intro j _
      omega
    intro a ha
    have h := (mem_filter.mp ha).2.1
    rw [if_pos h,Nat.add_sub_of_le h]
  intro a ha hn
  simp only [A,mem_filter,ha,true_and] at hn
  split
  next h => rw [coeffZero _ _ (by omega),mul_zero,zero_mul]
  exact zero_mul _

theorem twistEq (L : List Packet) (x y : ℕ) :
    twist L x y = ∑ i ∈ range (size L+1), coeff L i * (x^i*y^(size L-i)) := by
  induction L with
  | nil => simp [size,twist,coeff]
  | cons z L ih =>
    rw [twist,ih,coeffSum,add_pow,sum_mul]
    apply sum_congr rfl
    intro i hi
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [mem_range] at hi hj
    have h : size (z::L)-(i+j) = z.1-i+(size L-j) := by
      rw [sizeCons]
      omega
    rw [h,pow_add,pow_add,mul_pow]
    simp only [Nat.cast_id]
    ring

#print axioms twistEq
