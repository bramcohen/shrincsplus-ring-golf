import Uniform2754ChainRadiusProofJointShiftLightVector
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



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank


namespace Later
def valid (w : Window) (q : ℕ) := w.k+w.x+w.y+w.z ≤ q

theorem partBound (t n : ℕ) (F : ℕ → ℕ) (h : ∀ a ≤ 4, F a ≤ 2^15) :
    Paired.palette t n F ≤ (2^15)^(n+1) := by
  unfold Paired.palette
  let a := min t n
  let o := if t=2 then 1 else 0
  refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_left (h 1 (by decide)) (n-a))
     (Nat.mul_le_mul (Nat.pow_le_pow_left (h 2 (by decide)) (a-o))
       (Nat.pow_le_pow_left (h 4 (by decide)) o))) ?_
  rw [←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by unfold a o;split <;> omega)

theorem gateRoom (w : Window) (u b a t : ℕ) (hu : u ≤ 64)
    (ha : a=2 ∨ a=3) (ht : t ≤ 4) :
    1 + rateUnit u b false a (Paired.Duty.RefinedGate.trim w a t) * 1 +
      rateUnit u b true a (Paired.Duty.RefinedGate.trim w a t) * 1 ≤ 2^15 := by
  have d : den u b /4096 ≤ 2016 := by unfold den;split_ifs <;> omega
  have z : Paired.Duty.RefinedGate.trim w a t ≤ 4 := by
    unfold Paired.Duty.RefinedGate.trim;split <;> omega
  have e (p : Bool) : rateUnit u b p a (Paired.Duty.RefinedGate.trim w a t) ≤ 8*2016 := by
    apply Nat.mul_le_mul _ d
    unfold Paired.enter
    split_ifs <;> omega
  have et := e true
  have ef := e false
  omega

theorem room (q u b : ℕ) (w : Window) (hq : q≤28) (hu : u≤64) (hw : valid w q) :
    Paired.Duty.RefinedGate.capBase w u b q ≤ 2^590 := by
  have ex : 1 + num u b * 1 + num u b * 1 ≤ 2^15 := by unfold num;split_ifs <;> omega
  have p : Paired.Duty.RefinedGate.integerBlock w u b q 1 1 ≤ (2^15)^30 := by
    simp only [Paired.Duty.RefinedGate.integerBlock,Paired.blockProduct,
      Paired.Duty.erased,one_pow,one_mul]
    refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul
      (partBound _ _ _ (gateRoom w u b 2 · hu (Or.inl rfl) ·))
      (partBound _ _ _ (gateRoom w u b 3 · hu (Or.inr rfl) ·)))
      (Nat.pow_le_pow_left ex _)) ?_
    rw [←pow_add,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold valid at hw;omega)
  exact (Nat.add_le_add_left p 1).trans (by decide +kernel)

theorem small (q u b : ℕ) (w : Window) (hq : q≤28) (hu : u≤64) (hw : valid w q) :
    ∀ r, incomingWord u b q w r ≤ 2^590 := by
  intro r
  unfold incomingWord
  exact (_root_.Alias29.Radix.unpackLt _ _ _
    (by unfold Paired.Duty.RefinedGate.capBase;omega)).le.trans (room q u b w hq hu hw)
#print axioms small
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
