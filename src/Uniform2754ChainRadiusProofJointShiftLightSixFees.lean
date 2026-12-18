import Uniform2754ChainRadiusProofJointShiftLightSixLanes
import Uniform2754ChainRadiusProofJointShiftLightMenuPrice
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


open Polynomial _root_.Uniform2754.Small.Packed

namespace SmallLane

def cold (n x y : ℕ) :=
  boolMax 4 fun a =>
    let f := away a
    let v := (f 4).toNat+(f 2).toNat
    let u := (f 5).toNat+(f 3).toNat
    if v+u ≤ n then laneWord (coldList n v u) 0 x y else 0

theorem coldBound (q : ℕ) (hq : q ≤ 28) (d : Fin 4) (w : Window) (x y : ℕ) :
    coldLane q d w x y ≤ cold (q-w.k-w.x) x y := by
  unfold coldLane chooseMax cold
  apply boolMax_le.mpr
  intro a
  split
  · next h =>
    let f := away a
    have hb := (flagYes ..).mp h
    have b := hb.1.2.2.2.1
    have s := hb.2
    have cap : (f 4).toNat+(f 2).toNat+((f 5).toNat+(f 3).toNat) ≤ q-w.k-w.x := by
      unfold f
      omega
    have spanEq : span (coldGroups (upperProfile q d w 0 0 f)) = q-w.k-w.x := by
      unfold upperProfile
      refine fixedSpan _ _ _ _ ((f 2).toNat+(f 3).toNat) ((f 4).toNat+(f 5).toNat) _
        ?_ ?_ ?_ le_rfl le_rfl
      · unfold f; omega
      · exact ((flagYes ..).mp h).1.2.1
      · exact s
    refine le_trans ?_ (boolMax_le.mp le_rfl a)
    dsimp only
    rw [if_pos cap]
    exact (relaxWord _ x y (by rw [spanEq];omega)).trans (by rw [spanEq];exact le_rfl)
  exact Nat.zero_le _

def hot (n x y : ℕ) (a : Bool) :=
  boolMax 2 fun t =>
    let f := near t
    if (f 0).toNat+(f 1).toNat ≤ n then
      let g := LatePair.decode n n 0 0 f
      let v := laneWord (quietGroups g) 1 x y
      if a then v else laneWord (hotGroups g) 1 x y - v
    else 0

theorem hotBound (q : ℕ) (d : Fin 4) (w : Window) (x y : ℕ) (a : Bool) :
    hotLane q d w x y a ≤ hot w.x x y a := by
  unfold hotLane chooseMax hot
  apply boolMax_le.mpr
  intro t
  split
  · next h =>
    have c : ((near t) 0).toNat+((near t) 1).toNat ≤ w.x := ((flagYes ..).mp h).1.1
    refine le_trans ?_ (boolMax_le.mp le_rfl t)
    dsimp only
    rw [if_pos c]
    exact le_rfl
  exact Nat.zero_le _

def fees (b A : ℕ) (F : OwnerFee) :=
  ∑ p ∈ range (min 26 (b-1)), ∑ t ∈ admissibleAges b A p,
    ∑ D ∈ Ico 2 (b-p+1), ∑ k ∈ range (D+1),
      multiply (cold (b-A) (p-t) (D-k)) (fun _ =>
        multiply (hot A t k false) (fun _ => F p t false D k) +
        multiply (hot A t k true) (fun _ => F p t true D k))

theorem feesBound (q : ℕ) (hq : q ≤ 28) (d : Fin 4) (w : Window)
    (G F : OwnerFee)
    (h : ∀ p t a D k, 2 ≤ D → D+p ≤ q-w.k →
      G p t a D k ≤ F p t a D k) :
    cutLanes q d w (q-w.k) 1 G ≤ fees (q-w.k) w.x F := by
  unfold cutLanes fees
  refine sum_le_sum fun p hp => sum_le_sum fun t _ =>
    sum_le_sum fun D hD => sum_le_sum fun k _ => ?_
  rw [mem_range] at hp
  rw [mem_Ico] at hD
  simp only [multiplyEq,← coldEq,← hotEq,← quietEq]
  exact Nat.mul_le_mul (coldBound q hq _ _ _ _) (Nat.add_le_add
    (Nat.mul_le_mul (hotBound q _ _ _ _ _) (h _ _ _ _ _ hD.1 (by omega)))
    (Nat.mul_le_mul (hotBound q _ _ _ _ _) (h _ _ _ _ _ hD.1 (by omega))))

def price (q r b s A : ℕ) (G : GroupPrice) :=
  fees b A (menuFee q r b s A G)

theorem priceBound {q r : ℕ} {d : Fin 4} {m : Mask} {G : GroupPrice}
    (w : Window) (bound : MenuBound q r (q-w.k) d m G)
    (front : emptyFront r q d (q-w.k) m 1)
    (s : ℕ) (ok : s+r ≤ w.k) (hw : w.k≤q) (hq : q≤7) :
    cached gridUnit q d w s m r ≤ price q r (q-w.k) s w.x G := by
  refine (quoted _ _ _ _ _ _ _ _ front).trans ?_
  exact feesBound _ (by omega) _ _ _ _ fun p t a D k hD hp =>
    menuFeeBound bound s w.x p t a D k (by omega) hD hp hq

#print axioms priceBound
end SmallLane
end WideFinal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
