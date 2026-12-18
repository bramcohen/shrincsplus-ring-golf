import Uniform2754ChainRadiusProofJointShiftLightSolo
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000




open PhysicalSum.ChainRim
namespace WideFinal


set_option maxHeartbeats 4500000




open Bands.Cohorts.ChainRim.Narrow.Carry (finalCeiling lastLayer)
open Bands.Cohorts.ChainRim.Adjusted.Tight
open PhysicalSum.ChainRim.PackedRow.MenuDP


set_option maxHeartbeats 7500000
set_option maxRecDepth 44000


open PhysicalSum.ChainRim.PackedRow.MenuDP.Shift






open Wide.History2754.Draws






open Wide.History2754.Draws
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk





def oneMask (R : ℕ) (i : Fin 3) (d : Fin 4) (w : Window) (E L : ℕ) :=
  let z := advance w E L
  let H := fun t : Bool => if t then L else E
  if z.k≤1 then
    weight 5 (Event.width i) w.k H 3 (3-z.k) (E+L) z.k ∅ {d} * soloThree R d z
  else 0

theorem oneMaskLe (R : ℕ) (i : Fin 3) (d : Fin 4) (w : Window) (E L : ℕ)
    (hi : w.k+E+L≤3) :
    contracted 5 R i 3 d false false w E L ≤ oneMask R i d w E L := by
  refine (boundThree _ _ _ _ _ _ _ _ hi).trans ?_
  unfold frontThree oneMask
  dsimp only
  split
  · next hl =>
    rw [sum_eq_single_of_mem (advance w E L).k (mem_range.mpr (Nat.lt_succ_self _))]
    · have mem : {d} ∈ Paired.Duty.selected d false false :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by simp⟩,Or.inl rfl⟩
      rw [sum_eq_single_of_mem _ mem]
      · split
        · next h =>
          have x := card_eq_zero.mp h
          have good : {d} ∈ Bands.first d := mem_filter.mpr ⟨(mem_filter.mp mem).1,x⟩
          rw [residualThreeEq _ _ _ _ _ le_rfl hl,x]
          apply Nat.mul_le_mul_left
          simpa only [card_singleton,if_true] using soloThreeLe R d _ _ good hl
        · exact Nat.zero_le _
      · intro m hm ne
        split
        · next h =>
          have hm' := (mem_filter.mp hm).1
          have good : m ∈ Bands.first d := mem_filter.mpr ⟨hm',card_eq_zero.mp h⟩
          have diff : m.card ≠ 1 := by
            intro c
            obtain ⟨b,rfl⟩ := card_eq_one.mp c
            exact ne (by rw [mem_singleton.mp (mem_filter.mp hm').2])
          have zero := soloThreeLe R d _ _ good hl
          rw [if_neg diff] at zero
          rw [residualThreeEq _ _ _ _ _ le_rfl hl,Nat.eq_zero_of_le_zero zero,mul_zero]
        rfl
    · intro s hs ne
      have hs' := Nat.le_of_lt_succ (mem_range.mp hs)
      refine sum_eq_zero fun m _ => ?_
      simp only [residualThreeEq R d _ s m hs' hl,residualThree,if_neg ne,mul_zero,ite_self]
  exact le_rfl

#print axioms oneMaskLe
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
