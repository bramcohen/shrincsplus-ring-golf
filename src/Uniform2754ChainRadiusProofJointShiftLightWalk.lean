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
section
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



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric







open _root_.AgeWords


open Paired.RapidRank


namespace Later

theorem nextEq (C u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ)
    (F G : Paired.Duty.Numeric.Kernel) (n : ℕ)
    (hg : ∀ a x, valid x q → F a true x = G a true x) :
    vectorCost C u b q w i j M F n = vectorCost C u b q w i j M G n := by
  unfold vectorCost
  split
  · next h =>
    apply congrArg ((den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) * ·)
    refine sum_congr rfl fun s hs => sum_congr rfl fun a _ => sum_congr rfl fun t _ => ?_
    have hh := mem_range.mp hs
    rw [hg]
    simp only [valid, Paired.Duty.fullStep]
    omega
  · rfl

def walk (C u q : ℕ) (F : Paired.Duty.Numeric.Kernel) : ℕ → Paired.Duty.Numeric.Kernel
  | 0 => F
  | m+1 => fun i j w =>
    let b := 7-(m+1)
    ∑ n ∈ range (q+1), vectorCost C u b q w i j (incomingWord u b q w) (walk C u q F m) n

theorem walkEq (C u q : ℕ) (F : Paired.Duty.Numeric.Kernel)
    (hc : C ≤ 8) (hu : u ≤ 64) (hq : q ≤ 28) (m : ℕ) :
    ∀ i j w, valid w q → walk C u q F m i j w = slicedRoll C u q F m i j w := by
  induction m with
  | zero => intros;rfl
  | succ m ih =>
    intro i j w hw
    simp only [walk,slicedRoll,slicedPass]
    refine sum_congr rfl fun n _ => ?_
    rw [nextEq _ _ _ _ _ _ _ _ _ _ _ (fun a x => ih a true x),
      vectorCostEq _ _ _ _ _ _ _ _ _ _ hc (by omega) hq (small _ _ _ _ hq hu hw)]

def completeStage (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (V : Marked → ℕ) :=
  let u := Event.width i
  let G := walk C u q (fun k _ w => WideFinal.invoice C R i q d k false w) (7-(b.val+1))
  ∑ y ∈ (allMarked q).image young, ∑ n ∈ range (q+1),
    vectorCost C u b.val q (Paired.Duty.start y) false false (incoming q u b.val 14 y (V y)) G n

theorem completeStageEq (C R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11) (V : Marked → ℕ)
    (hc : C ≤ 8) (hb : b.val ≤ 7) (hq : q ≤ 28) :
    completeStage C R i q d b V = lightStage C R 14 i q d b V := by
  rw [←vectorStageEq _ _ _ _ _ _ _ hc hb hq]
  have hu : Event.width i ≤ 64 := by fin_cases i <;> decide +kernel
  unfold completeStage vectorStage
  dsimp only
  refine sum_congr rfl fun y _ => sum_congr rfl fun n _ => ?_
  apply nextEq
  exact fun a x hx => walkEq _ _ _ _ hc hu hq _ a true x hx

#print axioms completeStageEq
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
