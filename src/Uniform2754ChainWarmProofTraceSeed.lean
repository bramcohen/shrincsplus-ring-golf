import Uniform2754ChainWarmProofTraceStep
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

def initialSet (q : ℕ) (K : PolicyRow) :=
  ((range (q+1)).filter fun l => l ≠ 0 ∧ K 7 (initialMark l)).image initialMark

def initialWild (u q scale : ℕ) (K : PolicyRow) (l : ℕ) :=
  if l = 0 then 0 else if K 7 (initialMark l) then 0
  else up (seedMass u q l) (u^q) scale

theorem initialSound {s : Marked} {q : ℕ} {K : PolicyRow} (h : s ∈ initialSet q K) :
    Sound s q := by
  obtain ⟨l,hl,rfl⟩ := mem_image.mp h
  have t := mem_range.mp (mem_filter.mp hl).1
  simp [initialMark,Sound,Counts.size,show l ≤ q by omega]

theorem startMixed {u q scale : ℕ} (K : PolicyRow) (hu : 0 < u) (hs : 0 < scale) :
    Below q (seed u q K)
      (rowMass (initialSet q K) (fun s => seedMass u q s.base.lit) (u^q) +
      wild q scale (initialWild u q scale K)) := by
  intro f nn
  refine (seedRound K hu hs f nn).trans (le_of_eq ?_)
  have inj : Function.Injective initialMark :=
    fun l r h => congrArg (fun s : Marked => s.base.lit) h
  simp only [Pi.add_apply,seedTable,rowMass,wild,initialSet,initialWild]
  rw [sum_image inj.injOn,sum_filter,←sum_add_distrib]
  apply sum_congr rfl
  intro l _
  by_cases z : l = 0
  · simp [z]
  by_cases k : K 7 (initialMark l)
  · simp [z,k] <;> simp [initialMark]
  simp [z,k]

/-- Reduce the two regrouping inequalities to one integer comparison per
    resulting key, with zero mass outside the nominated result set. -/
theorem gather {α β : Type} [DecidableEq β] (I : Finset α) (J : Finset β)
    (key : α → β) (a : α → ℕ) (b : β → ℕ) (den : ℕ)
    (cover : ∀ i ∈ I, 0 < a i → key i ∈ J)
    (check : ∀ j ∈ J, ∑ i ∈ I.filter (fun i => key i=j),a i ≤ b j) :
    Dominates (fun f => ∑ i ∈ I,(a i:ℚ)/den * f (key i))
      (fun f => ∑ j ∈ J,(b j:ℚ)/den * f j) := by
  intro f nn
  calc
    _ = ∑ i ∈ I, ∑ j ∈ J, if key i=j then (a i:ℚ)/den * f j else 0 := by
      apply sum_congr rfl
      intro i hi
      by_cases z : a i=0
      · simp [z]
      simp [cover _ hi (Nat.pos_of_ne_zero z)]
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro j hj
      rw [←sum_filter,←sum_mul,←sum_div,←Nat.cast_sum]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr (check j hj)) (by positivity)) (nn j)

#print axioms startMixed
#print axioms gather
