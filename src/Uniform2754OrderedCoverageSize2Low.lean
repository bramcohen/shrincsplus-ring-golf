import Uniform2754OrderedMenuOfCoverage

namespace Uniform2754.PriceBridge
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical

set_option maxHeartbeats 3000000
set_option maxRecDepth 200000

def sizeRowTwo (i : ℕ) : Prop :=
  Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Active 2 (i + 1) →
    (∀ j < 32, 26 ≤ j → projB 2 (fineDest 2 (i + 1) + 1) j (8 : Fin 9) = true) ∧
    (∀ m : Fin 9, 6 ≤ m.val →
      projB 2 (Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.dest 2 (i + 1) + 1) 32 m = true)

instance (i : ℕ) : Decidable (sizeRowTwo i) := by unfold sizeRowTwo; infer_instance

theorem sizeRowsTwoLow : ∀ i < 60, sizeRowTwo i := by decide +kernel

#print axioms sizeRowsTwoLow

end Uniform2754.PriceBridge
