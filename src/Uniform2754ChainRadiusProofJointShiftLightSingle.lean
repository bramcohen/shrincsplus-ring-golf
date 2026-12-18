import Uniform2754ChainRadiusProofJointShiftLightQuoteTest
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





theorem noneThree (R : ℕ) (d : Fin 4) (l : Mask) (b A D k : ℕ) (a : Bool)
    (hb : b≤3) (hd : D≤b) :
    cubeFees R 3 d l 0 b 0 A 0 0 a D k = 0 := by
  rw [←quoteFeesEq]
  apply emptyQuote
  change D + (3-0-0-(b-0)) ≤ 3
  omega

def residualThree (R : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask) :=
  let p := 1-s
  let b := 3-w.k
  let F := quoteFees R 3 d m 0 b s w.x
  if s=w.k then
    ∑ t ∈ admissibleAges b w.x p, ∑ k ∈ range 3,
      coldRows 3 d w 0 0 (p-t) (2-k) *
        (hotRows 3 d w 0 0 t k * F p t false 2 k + quietRows 3 d w 0 0 t k * F p t true 2 k)
  else 0

theorem residualThreeEq (R : ℕ) (d : Fin 4) (w : Window) (s : ℕ) (m : Mask)
    (hs : s≤w.k) (hw : w.k≤1) :
    cutLanes 3 d w (3-w.k) 1 (cubeFees R 3 d m 0 (3-w.k) s w.x) =
      residualThree R d w s m := by
  unfold cutLanes residualThree
  dsimp only
  rw [quoteFeesEq]
  have z (p : ℕ) (hp : p ∈ range (min 26 (3-w.k-1))) (ne : s≠w.k ∨ p≠1-s) :
      s=0 ∧ p=0 := by rw [mem_range] at hp;omega
  split
  · next eq =>
    rw [sum_eq_single (1-s)]
    · refine sum_congr rfl fun t _ => ?_
      rw [sum_eq_single 2]
      · intro D hd nd
        rw [mem_Ico] at hd
        omega
      · intro h
        rw [mem_Ico] at h
        omega
    · intro p hp ne
      obtain ⟨e,rfl⟩ := z p hp (Or.inr ne)
      rw [e]
      refine sum_eq_zero fun t ht => sum_eq_zero fun D hd => sum_eq_zero fun k _ => ?_
      have et := mem_range.mp (mem_filter.mp ht).1
      rw [mem_Ico] at hd
      rw [show t=0 by omega]
      simp only [noneThree R d m (3-w.k) w.x D k _ (by omega) (by omega),mul_zero,add_zero]
    · intro h
      rw [mem_range] at h
      omega
  · next ne =>
    refine sum_eq_zero fun p hp => sum_eq_zero fun t ht => sum_eq_zero fun D hd =>
      sum_eq_zero fun k _ => ?_
    obtain ⟨e,rfl⟩ := z p hp (Or.inl ne)
    subst s
    have et := mem_range.mp (mem_filter.mp ht).1
    rw [mem_Ico] at hd
    rw [show t=0 by omega]
    simp only [noneThree R d m (3-w.k) w.x D k _ (by omega) (by omega),mul_zero,add_zero]

#print axioms residualThreeEq
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
