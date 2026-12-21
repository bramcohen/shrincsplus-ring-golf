import Uniform2754T2Sources
import Uniform2754LightCostBridge

/-! UNTESTED. Evaluate the full cached numerator with natural-number
loops. A zero lane does not require evaluation of its tariff. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
open _root_.Uniform2754.LightCost (sumTo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

def lanePay (weight : ℕ) (price : Unit → ℕ) :=
  if weight = 0 then 0 else weight * price ()

theorem lanePay_eq (weight : ℕ) (price : Unit → ℕ) :
    lanePay weight price = weight * price () := by
  unfold lanePay
  split
  · rename_i h
    rw [h, zero_mul]
  · rfl

def evalLanes (b A : ℕ) (cold hot quiet : ℕ → ℕ → ℕ)
    (fee : ℕ → ℕ → Bool → ℕ → ℕ → ℕ) :=
  sumTo (fun p => sumTo (fun t =>
    if t ≤ A ∧ p+A ≤ b+t then
      sumTo (fun D => sumTo (fun k =>
        lanePay (cold (p-t) (D-k)) fun _ =>
          lanePay (hot t k) (fun _ => fee p t false D k) +
          lanePay (quiet t k) (fun _ => fee p t true D k)) (D+1)) (b-p+1)
    else 0) (p+1)) (min 25 b+1)

theorem evalLanes_eq (q : ℕ) (d : Fin 4) (z : Window) (b A : ℕ)
    (fee : ℕ → ℕ → Bool → ℕ → ℕ → ℕ) :
    evalLanes b A (coldRows q d z 0 0) (hotRows q d z 0 0) (quietRows q d z 0 0) fee =
      splitLanes q d z 0 0 b A fee := by
  simp only [evalLanes, lightSumTo_eq, lanePay_eq, splitLanes, admissibleAges, sum_filter]

def evalCached (R q : ℕ) (d : Fin 4) (z : Window) (s : ℕ) (m : Mask) (r : ℕ) :=
  evalLanes (q-z.k) z.x (coldRows q d z 0 0) (hotRows q d z 0 0) (quietRows q d z 0 0)
    (feeUpper R q d m r (q-z.k) s z.x)

theorem evalCached_eq (R q : ℕ) (d : Fin 4) (z : Window) (s : ℕ) (m : Mask) (r : ℕ) :
    evalCached R q d z s m r = cachedUpper R q d z s m r :=
  evalLanes_eq q d z (q-z.k) z.x _

#print axioms evalCached_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
