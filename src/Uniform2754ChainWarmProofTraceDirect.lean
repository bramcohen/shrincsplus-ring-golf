import Uniform2754ChainWarmProofTraceRounded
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

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct
open Machine (pairCost keyList)
open _root_.Uniform2754.Small.Packed (limb)

theorem pairEq {q : ℕ} (I : Finset Arrival) (w : Arrival → ℕ)
    (valid : ∀ a ∈ I,a.legal q) (b : Key) :
    pairCost I w b = ∑ a ∈ I.filter (fun a => a.key=b), w a := by
  apply le_antisymm _ (atMostTwo I valid w b)
  let f := fun a => if a ∈ I ∧ a.key=b then w a else 0
  have neq : retrieve b 0 ≠ retrieve b 1 := fun e =>
    Nat.zero_ne_one (congrArg Arrival.tagged e)
  change f (retrieve b 0) + f (retrieve b 1) ≤ _
  rw [← sum_pair neq]
  calc
    _ ≤ ∑ a ∈ ({retrieve b 0,retrieve b 1} ∪ I : Finset Arrival), f a :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; exact Nat.zero_le _)
    _ = ∑ a ∈ I.filter (fun a => a.key=b), w a := by
      rw [show f = (fun a => if a ∈ I ∧ a.key=b then w a else 0) by rfl,←sum_filter]
      congr 1
      ext a
      simp only [mem_filter,mem_union]
      tauto

theorem collapse {q : ℕ} (I : Finset Arrival) (w : Arrival → ℕ)
    (valid : ∀ a ∈ I,a.legal q) (f : Key → ℕ) :
    ∑ x ∈ keyList I w,pairCost I w x * f x = ∑ a ∈ I,w a * f a.key := by
  simp only [pairEq I w valid,sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  by_cases h : w a=0
  · simp [h]
  have hk : a.key ∈ keyList I w := mem_image_of_mem _ (mem_filter.mpr ⟨ha,Nat.pos_of_ne_zero h⟩)
  simp [hk]

def directSum (V : Quote) (I : Finset Arrival) (w : Arrival → ℕ) (e : Emission) :=
  ∑ a ∈ I, w a *
    (if bucket a.key=e.1 then offers V e.2.1 a.key e.2.2 else 0)

theorem paid {q : ℕ} (I : Finset Arrival) (w : Arrival → ℕ)
    (valid : ∀ a ∈ I,a.legal q) (V : Quote) (unit p d scale : ℕ)
    (e : Emission) (he : e.2.2 ≤ e.1.live) :
    issuedMass V unit p d scale (keyList I w) (pairCost I w)
      (rankBase V (keyList I w) (pairCost I w)) e =
    up (directSum V I w e) (d*unit) scale := by
  unfold issuedMass
  dsimp only
  rw [unpack _ _ _ _ _ (Nat.lt_succ_of_le he),sum_filter]
  · unfold directSum
    rw [←collapse I w valid (fun x => if bucket x=e.1 then offers V e.2.1 x e.2.2 else 0)]
    simp only [mul_ite,mul_zero]
  unfold rankBase
  cases e.2.1
  · exact Nat.lt_succ_of_le (le_max_right ..)
  exact Nat.lt_succ_of_le (le_max_left ..)

#print axioms paid
