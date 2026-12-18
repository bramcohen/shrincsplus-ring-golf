import Uniform2754ChainWarmProofTraceSent
import Uniform2754ChainWarmProofTraceUse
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
namespace Send
open PhysicalSum.ChainRim.Temperature (joint)

abbrev MidOK (B : WarmCore.Cube) := WarmCore.cubeOK (WarmCore.check WarmCore.book16_7_0 WarmCore.book16_7_2) B
abbrev EndOK (B : WarmCore.Cube) := WarmCore.cubeOK (WarmCore.last WarmCore.book16_8_1) B

def midPrice (B : WarmCore.Cube) : PairCharges := fun _ m l n t j z =>
  (Narrow.Carry.ceiling B (l+n) n t j (maskSlot m) z : ℚ)/((2^500:ℕ):ℚ)
def endPrice (B : WarmCore.Cube) : EndCharges := fun m l n t j =>
  (Narrow.Carry.finalCeiling B (l+n) n t j (maskSlot m) : ℚ)/((2^500:ℕ):ℚ)
abbrev source := lanes shelf (2^500) 16
abbrev target := finalLane HistU16B8N1.catalogue (2^500)

theorem midBound {B : WarmCore.Cube} (b : MidOK B) {l n t j : ℕ}
    (m : Mask) (hx : l+n ≤ 28) (ht : t≤n) (hj : j ≤ l+n) (z : Bool) :
    source 7 m l n t j z ≤ midPrice B 7 m l n t j z := by
  unfold source lanes midPrice
  split
  · positivity
  next h =>
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Narrow.Carry.middle
      (w:=7) (by decide) b hx ht hj (maskSlot m) z (fun e c => h ⟨e,c⟩))) (by positivity)

theorem endBound {B : WarmCore.Cube} (b : EndOK B) {l n t j : ℕ}
    (m : Mask) (hx : l+n ≤ 28) (ht : t≤n) (hj : j ≤ l+n) :
    target m l n t j ≤ endPrice B m l n t j := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr
    (Narrow.Carry.lastLayer b hx ht hj (maskSlot m))) (by positivity)

theorem lastNN (u k q : ℕ) (d : Fin 4) (W : Library) (m : Mask) (j : ℕ) (r : Marked) :
    0 ≤ lastCharge u k q d W target m j r := by
  unfold lastCharge Adjusted.close
  apply sum_nonneg
  intro w _
  unfold Adjusted.lastStep
  refine Adjusted.planNonneg _ _ _ (currentPos ..) _ ?_
  intro n t c y x
  split
  · apply sum_nonneg
    intro i _
    apply mul_nonneg _ (le_max_left ..)
    unfold target finalLane
    positivity
  exact le_rfl

theorem lastUpper {B : WarmCore.Cube} (b : EndOK B) {s : Marked} {q : ℕ} (hq : q≤28)
    (hs : Sound s q) (k : ℕ) (D : Offset.EndPrices) :
    Adjusted.close 16 k q target s D ≤ Adjusted.close 16 k q (endPrice B) s D := by
  apply sum_le_sum
  intro m _
  apply Adjusted.planOrder (currentPos ..) hs
  intro n t c y x h
  split
  · apply sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right
      (endBound b m (h.fit.2.1.trans hq) h.1 (Nat.lt_succ_iff.mp (mem_range.mp hj))) (le_max_left ..)
  exact le_rfl

theorem finalUpper {B C : WarmCore.Cube} (b : MidOK B) (c : EndOK C)
    {q : ℕ} (hq : q≤28) (d : Fin 4) {s : Marked} (hs : Sound s q) :
    RoundedRates.terminal q d (.inl s) ≤ pay 16 26 q d sharedRaw.expand (midPrice B) (endPrice C) s := by
  rw [read]
  apply sum_le_sum
  intro m _
  apply Adjusted.planOrder (currentPos ..) hs
  intro n t h y x e
  split
  · apply sum_le_sum
    intro j hj
    have a := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have p := midBound b m (e.fit.2.1.trans hq) e.1 a
    refine mul_le_mul (add_le_add (p false) (p true)) ?_ (lastNN ..) (by unfold midPrice; positivity)
    rw [←same _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0,←same _ _ _ _ _ _ _ _ _ _ _ _ _ _ 0]
    exact lastUpper c hq (hs.advance e a (by decide : 0≤1) (fun _ => rfl)) _ _
  exact le_rfl

#print axioms finalUpper
