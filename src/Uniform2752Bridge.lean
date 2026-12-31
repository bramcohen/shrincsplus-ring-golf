import Alt131
import Uniform2753ScreenRates
namespace Uniform2752.Bridge
open Alt131
open Uniform2753.CountScreen.Rates (powUpper pow_le_upper)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 10000
structure Data where
 NX : ℕ → ℕ
 NS : ℕ → ℕ
 CT : ℕ → ℕ
 Q : ℕ → ℕ
 SR : ℕ → ℕ
 O : ℕ → ℕ
def loss : ℕ → ℚ
 | 0 => 39/2^36 + 1/2^80
 | i+1 => 1/2^(ER i) + 1/2^86
def chance (d : Data) (i : ℕ) : ℚ := ((KH * d.NS i : ℕ) : ℚ) / 2^144
def scale : ℕ := 2^64
def skip (d : Data) (i : ℕ) : ℕ := scale - (KH * d.NS i * scale / 2^144)
def tape (d : Data) (i : ℕ) : ℚ := powUpper ((skip d i : ℚ) / scale) 22 (d.O i)
def reject (d : Data) (i : ℕ) : ℚ := ((d.NX i - d.NS i : ℕ) : ℚ) / d.NX i
def rate (d : Data) (i : ℕ) : ℚ := 1/2^(B i) + (d.Q i / 10^7)^14
def Gates (d : Data) (i : ℕ) : Prop :=
 0 < d.NS i ∧ d.NS i ≤ d.NX i ∧ KH * d.NX i * d.CT i < 2^144 ∧
   0 < 1-ZR*(1-chance d i) ∧
   ZR*chance d i ≤ (d.SR i / 10^10)*(1-ZR*(1-chance d i))
def Checks (d : Data) (i : ℕ) : Prop :=
 chance d i ≤ 1 ∧ (1-chance d i)*scale ≤ skip d i ∧ d.O i < 2^22 ∧
  loss i + tape d i + (reject d i)^14 ≤ rate d i ∧
  rate d i ≤ pL i ∧ pL i * ((2^B i-1 : ℕ) : ℚ) ≤ 1
instance (d : Data) (i : ℕ) : Decidable (Gates d i) := by unfold Gates; infer_instance
instance (d : Data) (i : ℕ) : Decidable (Checks d i) := by unfold Checks; infer_instance
end
end Uniform2752.Bridge
