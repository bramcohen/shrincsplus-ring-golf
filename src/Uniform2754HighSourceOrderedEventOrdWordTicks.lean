import Uniform2754HighSourceOrderedEventOrdPinDirect
import Uniform2754HighSourceOrderedEventOrdWordResult

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
open Finset RunChain ForestMass PinFlow
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000
def margin (large : Bool) (t : ℕ) : ℚ :=
  if large then (if t < 31 then 2501/2500 else 1000001/1000000) else 106/100

def upper (p : Forest.FPar) (t : ℕ) : ℚ :=
  ((rowWu D p.u p.q p.z t + FuN D (rowWu D p.u p.q p.z) (t+1) : ℕ) : ℚ) / D

theorem run_ticks (large wide z : Bool) : ∀ i : Fin 36,
    margin large (i.val+10)^2 * upper (parameters large wide z) (i.val+10) ≤ stepRate (i.val+10) := by
  cases large <;> cases wide <;> cases z <;> decide +kernel

def direct (u : Data) (t : ℕ) (a b c : Bool) (j : ℕ) : ℚ :=
  let i := child b (root a) j
  ((u.num t b c i : ℚ) / u.den t b c i) * ((u.partner t : ℚ) / D)

theorem direct_ticks (large : Bool) : ∀ i : Fin 36, ∀ a b c : Bool, ∀ j : Fin 2,
    direct (data large) (i.val+10) a b c j.val ≤ margin large (i.val+10) * stepFactor (i.val+10) := by
  cases large <;> decide +kernel

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
