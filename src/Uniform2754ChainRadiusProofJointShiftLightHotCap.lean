import Uniform2754ChainRadiusProofJointSize
import Uniform2754ChainRadiusProofJointGauge
import Uniform2754ChainRadiusProofJointShiftLightChoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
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


open Polynomial _root_.Uniform2754.Small.Packed

theorem laneLe (L : List LatePair.Joint.Group) (age m D : ℕ) (sz : span L ≤ 28)
    (ok : ∀ c ∈ L,c.enter+c.unit ≤ 16) :
    laneWord L age m D ≤ 17^span L := by
  let p := jointSeries (29-age) (L.map (setLane 1))
  let k := 29*D+m
  have fit : p.eval 1 < 2^128 := by
    unfold p
    rw [jointEval]
    exact safeLane _ L sz ok
  unfold laneWord
  rw [← jointEval,polynomial_limb p _ fit]
  apply le_trans (b:=p.eval 1)
  · have deg : p.natDegree < p.natDegree+k+1 := by omega
    rw [eval_eq_sum_range' deg]
    simp only [one_pow,mul_one]
    exact single_le_sum (f:=p.coeff) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show k < p.natDegree+k+1 by omega))
  unfold p
  rw [jointEval]
  apply le_trans (packSize _ _ ?_)
  · simp [span,setLane,List.map_map,Function.comp_def]
  intro c hc
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
  exact ok z hz

theorem coldLe (d : Fin 4) (w : Window) (x y : ℕ) :
    coldLane 3 d w x y ≤ 17^(3-w.k-w.x) := by
  unfold coldLane chooseMax
  apply boolMax_le.mpr
  intro a
  split
  · next h =>
    let f := away a
    have hb := (flagYes ..).mp h
    have b := hb.1.2.2.2.1
    have s := hb.2
    have spanEq : span (coldGroups (upperProfile 3 d w 0 0 f)) = 3-w.k-w.x := by
      unfold upperProfile
      refine fixedSpan _ _ _ _ ((f 2).toNat+(f 3).toNat) ((f 4).toNat+(f 5).toNat) _
        ?_ ?_ ?_ le_rfl le_rfl
      · unfold f; omega
      · exact ((flagYes ..).mp h).1.2.1
      · exact s
    refine (laneLe _ _ _ _ ?_ ?_).trans (by rw [spanEq])
    · rw [spanEq];omega
    intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hc
    exact (show ∀ z ∈ coldCodes,z.1+z.2.2.1 ≤ 16 by decide) z hz
  exact Nat.zero_le _

#print axioms coldLe
end WideFinal
end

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


open Polynomial _root_.Uniform2754.Small.Packed


theorem hotLe (d : Fin 4) (w : Window) (x y : ℕ) (a : Bool) :
    hotLane 3 d w x y a ≤ 17^w.x := by
  unfold hotLane chooseMax
  apply boolMax_le.mpr
  intro t
  split
  · next h =>
    let f := near t
    let g := upperProfile 3 d w 0 0 f
    have hb := (flagYes ..).mp h
    have c : (f 0).toNat+(f 1).toNat ≤ w.x := hb.1.1
    have b := hb.1.2.2.2.1
    have hw : w.x ≤ 28 := by omega
    have eq : span (hotGroups g) = w.x := by
      simp only [g,upperProfile,upperCold,span,hotGroups,hotCodes,List.map_cons,
        List.map_nil,List.sum_cons,List.sum_nil,groupOf,LatePair.decode]
      omega
    have eq' : span (quietGroups g) = w.x := by
      simp only [g,upperProfile,upperCold,span,quietGroups,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,LatePair.decode]
      omega
    change (if a then laneWord (quietGroups g) 1 x y else
      laneWord (hotGroups g) 1 x y - laneWord (quietGroups g) 1 x y) ≤ _
    split
    · refine (laneLe _ _ _ _ (eq'.le.trans hw) ?_).trans (by rw [eq'])
      intro v hv
      simp only [quietGroups,List.mem_cons,List.not_mem_nil,or_false] at hv
      rcases hv with rfl|rfl|rfl <;> norm_num
    · refine (Nat.sub_le _ _).trans ((laneLe _ _ _ _ (eq.le.trans hw) ?_).trans (by rw [eq]))
      intro v hv
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
      exact (show ∀ z ∈ hotCodes,z.1+z.2.2.1 ≤ 16 by decide) z hz
  exact Nat.zero_le _

#print axioms hotLe
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
