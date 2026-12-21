import Alias29HeavySum
import Uniform2754HighSourceTop
import Mathlib.Tactic.Ring

namespace Uniform2754.D1.Fresh
open Short2755 Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 4096

def ampNum (k : Fin 3) : ℕ :=
  if k = 0 then 5778971799139269180366343452091756344258785247802734375
  else if k = 1 then 562681508166064102951519037204184432899951934814453125
  else 68619696117812695481892565512705418646335601806640625

def ampDen (k : Fin 3) : ℕ := if k = 1 then 164659698117640192 else 658638792470560768

theorem ampDenPos : ∀ k : Fin 3, 0 < ampDen k := by decide +kernel

theorem ampExact : ∀ k : Fin 3,
    (npos k : ℚ) / 2^200 * (Load.unitCap k * 2) * 10^6 * 2^192 =
      (ampNum k : ℚ) / ampDen k := by decide +kernel

theorem ampPooled (i : Fin 28) (k : Fin 3) :
    Load.commonPrice k i * (Load.unitCap k * 2) * 10^6 * 2^192 =
      (↑(ampNum k * Load.pooled k (i.val+1)) : ℚ) / ampDen k := by
  rw [Load.commonPrice,Load.common,Nat.cast_mul,mul_div_right_comm,←ampExact]
  ring

theorem shortRateExact : ∀ k : Fin 3, degreeScale k.val 2 / 2048 =
    (↑(16*2^k.val : ℕ) : ℚ) / (↑(2048*(16*2^k.val-1) : ℕ) : ℚ) := by decide +kernel

#print axioms ampDenPos
#print axioms ampExact
#print axioms ampPooled
#print axioms shortRateExact
end Uniform2754.D1.Fresh
