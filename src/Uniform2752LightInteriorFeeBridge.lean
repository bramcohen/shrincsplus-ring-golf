import Uniform2754LightInteriorFee
import Uniform2752LightSixAmountBridge

/-! UNTESTED. Bridge from the Init-only `interiorFee` to `threeInterior`, and into the stage-six stored ratio.
`interiorFee_eq` takes the counted words as data with equations to `incomingWord`, `Reuse.lane` and `slicedWord`,
and `storedRatioFolded_six_interior` gives the first component of the stage-six `storedRatioFolded` as
`sixAmount 3` with the Init-only fee in place of `threeInterior`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

open _root_.Uniform2754.LightInteriorFee (interiorBill interiorRow interiorCost interiorFee)

theorem interiorFee_eq (u : ℕ) (w : Window) (d r Sv : ℕ) (price : ℕ → ℕ) (inc : ℕ → ℕ)
    (lane : ℕ → ℕ → ℕ) (sl : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hd : d = den u 6) (hr : r = radix 6) (hS : Sv = S)
    (hprice : price = fun g => groupPrice (Lcap g)) (hinc : inc = incomingWord u 6 3 w)
    (hlane : lane = Reuse.lane 3)
    (hsl : ∀ e l s (t : Fin 4), sl e l s t.val = slicedWord 5 u 6 w.k e l s false false false t) :
    interiorFee d r Sv price inc lane sl w.k w.x = threeInterior u w := by
  subst hd hr hS hprice hinc hlane
  have bill : ∀ n s (t : Fin 4),
      interiorBill (incomingWord u 6 3 w) (Reuse.lane 3) sl n s t.val = threeBill u 6 w false false n s t := by
    intro n s t
    unfold interiorBill threeBill
    congr 1
    funext e
    rw [hsl]
  have row : ∀ n s, interiorRow (fun g => groupPrice (Lcap g)) S (incomingWord u 6 3 w) (Reuse.lane 3) sl n s =
      threeRow u 6 w false false n s := by
    intro n s
    unfold interiorRow threeRow
    have h0 := bill n s 0
    have h1 := bill n s 1
    have h2 := bill n s 2
    have h3 := bill n s 3
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
    rw [h0, h1, h2]
    have h3' : interiorBill (incomingWord u 6 3 w) (Reuse.lane 3) sl n s 3 = threeBill u 6 w false false n s 3 :=
      h3
    rw [h3']
  have cost : ∀ n, interiorCost (den u 6) (radix 6) S (fun g => groupPrice (Lcap g)) (incomingWord u 6 3 w)
      (Reuse.lane 3) sl w.k w.x n = threeCost u 6 w false false n := by
    intro n
    unfold interiorCost threeCost
    have hrow : interiorRow (fun g => groupPrice (Lcap g)) S (incomingWord u 6 3 w) (Reuse.lane 3) sl n =
        threeRow u 6 w false false n := funext (row n)
    rw [hrow]
  unfold interiorFee threeInterior
  congr 1
  funext n
  exact cost n

#print axioms interiorFee_eq

namespace FittedLoad

theorem storedRatioFolded_six_interior (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) (i : Fin 3)
    (d r Sv : ℕ) (price : ℕ → ℕ) (lane : ℕ → ℕ → ℕ)
    (incW : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (slW : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hd : d = den (Event.width i) 6) (hr : r = radix 6) (hS : Sv = S)
    (hprice : price = fun g => groupPrice (Lcap g)) (hlane : lane = Reuse.lane 3)
    (hinc : ∀ k x y z a b t, incW k x y z a b t = incomingWord (Event.width i) 6 3 ⟨k,x,y,z,a,b,t⟩)
    (hsl : ∀ k x y z a b t e l s (c : Fin 4), slW k x y z a b t e l s c.val =
      slicedWord 5 (Event.width i) 6 k e l s false false false c) :
    (storedRatioFolded base tags hits 6 i).1 =
      _root_.Uniform2754.LightSixAmount.sixAmount 3
        (fun k x y z a b t => ((three sixBase).inputs 2).ordinary i 5 ⟨k,x,y,z,a,b,t⟩)
        (((three sixBase).inputs 2).wild i 5)
        (fun k x y z a b t => interiorFee d r Sv price (incW k x y z a b t) lane
          (slW k x y z a b t) k x) := by
  refine storedRatioFolded_six_fst base tags hits i _ ?_
  intro k x y z a b t
  exact interiorFee_eq (Event.width i) ⟨k,x,y,z,a,b,t⟩ d r Sv price (incW k x y z a b t) lane
    (slW k x y z a b t) hd hr hS hprice (funext fun r => by rw [hinc]) hlane (hsl k x y z a b t)

#print axioms storedRatioFolded_six_interior
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
