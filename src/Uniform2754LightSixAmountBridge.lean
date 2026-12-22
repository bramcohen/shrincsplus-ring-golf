import Uniform2754LightSixAmount
import Uniform2754LightFoldedStored

/-! UNTESTED. Bridge from the Init-only `sixAmount` to `prefixAmount`, and to the stage-six stored ratio.
`prefixAmount_eq_six` is definitional. `storedRatioFolded_six` gives the stage-six ratio of
`storedRatioFolded` (`b = 6`), and `storedRatioFolded_six_fst` states its numerator as `sixAmount 3` of
the load-three ordinary and wild counts and any flat fee that agrees with `threeInterior`. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000

theorem prefixAmount_eq_six (q : ℕ) (ordinary : Window → ℕ) (wild : ℕ → ℕ) (fee : Window → ℕ) :
    prefixAmount q ordinary wild fee =
      _root_.Uniform2754.LightSixAmount.sixAmount q
        (fun k x y z a b t => ordinary ⟨k,x,y,z,a,b,t⟩) wild
        (fun k x y z a b t => fee ⟨k,x,y,z,a,b,t⟩) := rfl

namespace FittedLoad

theorem storedRatioFolded_six (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) (i : Fin 3) :
    storedRatioFolded base tags hits 6 i = threeRatioSix sixBase i := by
  unfold storedRatioFolded
  simp

theorem storedRatioFolded_six_fst (base tags : Fin 3 → ℕ → Menu) (hits : Fin 3 → ℕ → ℕ) (i : Fin 3)
    (fee : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hfee : ∀ k x y z a b t, fee k x y z a b t = threeInterior (Event.width i) ⟨k,x,y,z,a,b,t⟩) :
    (storedRatioFolded base tags hits 6 i).1 =
      _root_.Uniform2754.LightSixAmount.sixAmount 3
        (fun k x y z a b t => ((three sixBase).inputs 2).ordinary i 5 ⟨k,x,y,z,a,b,t⟩)
        (((three sixBase).inputs 2).wild i 5) fee := by
  rw [storedRatioFolded_six, threeRatioSix]
  show prefixAmount 3 _ _ _ = _
  rw [prefixAmount_eq_six]
  congr 1
  funext k x y z a b t
  exact (hfee k x y z a b t).symm

#print axioms storedRatioFolded_six
#print axioms storedRatioFolded_six_fst
end FittedLoad
#print axioms prefixAmount_eq_six
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
