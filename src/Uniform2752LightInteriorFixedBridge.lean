import Uniform2754LightInteriorFixed
import Uniform2752LightInteriorFeeBridge

/-! UNTESTED. Bridge from the fixed Init-only inputs to `den`, `radix`, `S`, `Reuse.lane 3`, `Lcap` and
`groupPrice`, then `interiorFixed_eq` (equals `threeInterior`) and the stage-six corollary with only the
incoming word and sliced words as data. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

open _root_.Uniform2754.LightInteriorFixed (laneFixed capFixed priceFixed interiorFixed)

theorem den_six (u : ℕ) : den u 6 = 4096 := by
  unfold den
  simp

theorem radix_six : radix 6 = 1445 := by
  unfold radix
  simp

theorem lane_fixed : laneFixed = Reuse.lane 3 := rfl

theorem cap_fixed (k : ℕ) : capFixed k = Lcap k := rfl

theorem price_fixed : priceFixed = fun g => groupPrice (Lcap g) := rfl

theorem S_fixed : (2^24 : ℕ) = S := rfl

theorem interiorFixed_eq (u : ℕ) (w : Window) (inc : ℕ → ℕ) (sl : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hinc : inc = incomingWord u 6 3 w)
    (hsl : ∀ e l s (t : Fin 4), sl e l s t.val = slicedWord 5 u 6 w.k e l s false false false t) :
    interiorFixed inc sl w.k w.x = threeInterior u w :=
  interiorFee_eq u w 4096 1445 (2^24) priceFixed inc laneFixed sl (den_six u).symm radix_six.symm
    S_fixed price_fixed hinc lane_fixed hsl

namespace FittedLoad

theorem storedRatioFolded_six_fixed (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) (i : Fin 3)
    (incW : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (slW : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hinc : ∀ k x y z a b t, incW k x y z a b t = incomingWord (Event.width i) 6 3 ⟨k,x,y,z,a,b,t⟩)
    (hsl : ∀ k x y z a b t e l s (c : Fin 4), slW k x y z a b t e l s c.val =
      slicedWord 5 (Event.width i) 6 k e l s false false false c) :
    (storedRatioFolded base tags hits 6 i).1 =
      _root_.Uniform2754.LightSixAmount.sixAmount 3
        (fun k x y z a b t => ((three sixBase).inputs 2).ordinary i 5 ⟨k,x,y,z,a,b,t⟩)
        (((three sixBase).inputs 2).wild i 5)
        (fun k x y z a b t => interiorFixed (incW k x y z a b t) (slW k x y z a b t) k x) := by
  refine storedRatioFolded_six_fst base tags hits i _ ?_
  intro k x y z a b t
  exact (interiorFixed_eq (Event.width i) ⟨k,x,y,z,a,b,t⟩ (incW k x y z a b t) (slW k x y z a b t)
    (funext fun r => by rw [hinc]) (hsl k x y z a b t)).symm

#print axioms storedRatioFolded_six_fixed
end FittedLoad

#print axioms interiorFixed_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
