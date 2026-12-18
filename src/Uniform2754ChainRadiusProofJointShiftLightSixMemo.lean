import Uniform2754ChainRadiusProofJointShiftLightSixRun
import Uniform2754ChainRadiusProofJointShiftLightSixPrefix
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


namespace Six



namespace Memo

def quote (word k n e : ℕ) (i : Bool) :=
  let p := WarmCore.Intake.Light.RadiusSmall.cellIndex k n e
  let f := AgeWords.read 64 (2*p+i.toNat) word
  (f % 2^49) <<< (f >>> 49)

def Prices (u b q : ℕ) (F : CountFee) (word : ℕ) :=
  ∀ k n : Fin (q+1), k.val+n.val ≤ q → ∀ e : Fin (q+1), e.val ≤ n.val → ∀ i,
    (den u b)^(q-n.val) * (16*radix b)^(q-(k.val+n.val)) *
      dot u b k.val n.val e.val i true F ≤ quote word k.val n.val e.val i

def spend (u b q word : ℕ) (i : Bool) (w : Window) :=
  let M := incomingWord u b q w
  sumTo (fun n =>
    if w.k+w.x+n ≤ q then sumTo (fun e => M (lane q n e) * quote word w.k n e i) (n+1)
    else 0) (q+1)

theorem spendLe {u b q word : ℕ} {F : CountFee} (h : Prices u b q F word)
    (i : Bool) (w : Window) :
    countRun u b q F i w ≤ spend u b q word i w := by
  simp only [countRun,spend,sumTo_eq,lineCost]
  refine sum_le_sum fun n hn => ?_
  split
  · next hs =>
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    rw [mem_range] at he hn
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _
      (h ⟨w.k,by omega⟩ ⟨n,hn⟩ (by change w.k+n ≤ q; omega) ⟨e,by omega⟩ (by change e ≤ n; omega) i)
  exact le_rfl

def Ready (u b q word : ℕ) (G : CountFee) :=
  ∀ (k x y z : Fin (q+1)), k.val+x.val+y.val+z.val ≤ q →
    ∀ (ty tz : Fin 4) (h : Bool), (y.val=0 → ty.val=0) → (z.val=0 → tz.val=0) →
      spend u b q word h ⟨k,x,y,z,0,ty,tz⟩ ≤ G h k

theorem checked {u b q word : ℕ} {F G : CountFee} (p : Prices u b q F word)
    (ok : Ready u b q word G) : TaggedCount u b q F G := by
  intro k x y z hk ty tz i hy hz
  exact (spendLe p i _).trans (ok k x y z hk ty tz i hy hz)

#print axioms checked
end Memo
end Six
end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
