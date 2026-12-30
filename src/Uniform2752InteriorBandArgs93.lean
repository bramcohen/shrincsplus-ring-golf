import Uniform2752InteriorBandForm93

/-! Scalar price inputs for layout 93. See InteriorDirectSlots2752.md. -/
namespace Uniform2752InteriorBandPrice.Form93
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable (u : Coeff)

def amountA (x0 x1 x2 x3 x4 x5 x6 x7 : Nat) : Nat :=
  let a := 0
  let a := Nat.add a (Nat.mul (Nat.mul u.1.1 1) (Nat.pow x0 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.1.2.1 1) (Nat.pow x0 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.1.2.2.1 1) (Nat.pow x1 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.1.2.2.2.1 1) (Nat.pow x1 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.1.2.2.2.2.1 1) (Nat.pow x0 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.1.2.2.2.2.2.1 1) (Nat.pow x1 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.1.2.2.2.2.2.2.1 1) (Nat.pow x0 4))
  let a := Nat.add a (Nat.mul (Nat.mul u.1.2.2.2.2.2.2.2.1 1) (Nat.pow x1 4))
  let a := Nat.add a (Nat.mul (Nat.mul u.1.2.2.2.2.2.2.2.2.1 1) (Nat.pow x2 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.1.2.2.2.2.2.2.2.2.2 1) (Nat.pow x2 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.1.1 1) (Nat.pow x2 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.1.2.1 1) (Nat.pow x2 4))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.1.2.2.1 1) (Nat.pow x3 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.1.2.2.2.1 1) (Nat.pow x3 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.1.2.2.2.2.1 1) (Nat.pow x3 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.1.2.2.2.2.2.1 1) (Nat.pow x3 4))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.1.2.2.2.2.2.2.1 1) (Nat.pow x4 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.1.2.2.2.2.2.2.2.1 1) (Nat.pow x4 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.1.2.2.2.2.2.2.2.2.1 1) (Nat.pow x4 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.1.2.2.2.2.2.2.2.2.2 1) (Nat.pow x4 4))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.1.1 1) (Nat.pow x5 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.1.2.1 1) (Nat.pow x5 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.1.2.2.1 1) (Nat.pow x5 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.1.2.2.2.1 1) (Nat.pow x5 4))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.1.2.2.2.2.1 (Nat.mul 1 x6)) (Nat.pow x0 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.1.2.2.2.2.2.1 (Nat.mul 1 x6)) (Nat.pow x0 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.1.2.2.2.2.2.2.1 (Nat.mul 1 x6)) (Nat.pow x1 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul 1 x6)) (Nat.pow x1 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x6)) (Nat.pow x0 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul 1 x6)) (Nat.pow x1 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.1.1 (Nat.mul 1 x6)) (Nat.pow x2 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.1.2.1 (Nat.mul 1 x6)) (Nat.pow x2 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.1.2.2.1 (Nat.mul 1 x6)) (Nat.pow x2 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.1.2.2.2.1 (Nat.mul 1 x6)) (Nat.pow x3 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.1.2.2.2.2.1 (Nat.mul 1 x6)) (Nat.pow x3 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.1.2.2.2.2.2.1 (Nat.mul 1 x6)) (Nat.pow x3 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.1.2.2.2.2.2.2.1 (Nat.mul 1 x6)) (Nat.pow x4 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul 1 x6)) (Nat.pow x4 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x6)) (Nat.pow x4 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul 1 x6)) (Nat.pow x5 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.1.1 (Nat.mul 1 x6)) (Nat.pow x5 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.1.2.1 (Nat.mul 1 x6)) (Nat.pow x5 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.1.2.2.1 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x0 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.1.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x0 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.1.2.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x1 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.1.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x1 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.1.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x2 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x2 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x3 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x3 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.1.1 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x4 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.1.2.1 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x4 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.1.2.2.1 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x5 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.1.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x6)) (Nat.pow x5 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.1.2.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x6) x6) x6)) (Nat.pow x0 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.1.2.2.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x6) x6) x6)) (Nat.pow x1 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.1.2.2.2.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x6) x6) x6)) (Nat.pow x2 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x6) x6) x6)) (Nat.pow x3 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x6) x6) x6)) (Nat.pow x4 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul (Nat.mul (Nat.mul 1 x6) x6) x6)) (Nat.pow x5 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.1.1 (Nat.mul (Nat.mul (Nat.mul (Nat.mul 1 x6) x6) x6) x6)) (Nat.pow x0 0))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.1.2.1 (Nat.mul 1 x7)) (Nat.pow x0 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.1.2.2.1 (Nat.mul 1 x7)) (Nat.pow x0 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.1.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x1 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.1.2.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x1 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.1.2.2.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x0 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.1.2.2.2.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x1 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x2 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x2 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul 1 x7)) (Nat.pow x2 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.1.1 (Nat.mul 1 x7)) (Nat.pow x3 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.1.2.1 (Nat.mul 1 x7)) (Nat.pow x3 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.1.2.2.1 (Nat.mul 1 x7)) (Nat.pow x3 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.1.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x4 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.1.2.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x4 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.1.2.2.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x4 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x5 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x5 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x7)) (Nat.pow x5 3))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x0 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.1.1 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x0 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.1.2.1 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x1 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.1.2.2.1 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x1 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.1.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x2 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.1.2.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x2 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x3 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x3 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x4 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x4 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x5 1))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.2.1.1 (Nat.mul (Nat.mul 1 x6) x7)) (Nat.pow x5 2))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.2.1.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x6) x6) x7)) (Nat.pow x0 0))
  let a := Nat.add a (Nat.mul (Nat.mul u.2.2.2.2.2.2.2.2.2.1.2.2.1 (Nat.mul (Nat.mul 1 x7) x7)) (Nat.pow x0 0))
  a

def value1A (x0 x1 x2 x3 : Nat) : Nat :=
  let a := 0
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 1)
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x0) x0) x0))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x0) x1))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x0) x0) x1))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul (Nat.mul (Nat.mul 1 x0) x1) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.1.1 (Nat.mul (Nat.mul 1 x0) x0))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.1.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x0) x0) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.1.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x0) x0) x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x2) x2) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 (Nat.mul (Nat.mul 1 x2) x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x1) x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x0) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x0) x2) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x2) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul 1 x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.1.1 (Nat.mul (Nat.mul (Nat.mul 1 x0) x1) x1))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.1.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x1) x1) x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 (Nat.mul 1 x0))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x0) x1) x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x1) x1) x1))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x1) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x1) x2) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul 1 x1))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x0) x2) x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul (Nat.mul 1 x1) x1))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (Nat.mul (Nat.mul (Nat.mul 1 x1) x1) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 (Nat.mul (Nat.mul 1 x0) x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 (Nat.mul 1 x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 (Nat.mul (Nat.mul (Nat.mul 1 x1) x2) x3))
  a

def best1A (x0 x1 x2 x3 : Nat) := topDigit (value1A u x0 x1 x2 x3) u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 u.2.2.2.2.2.2.2.2.2.1.2.2.2.1

def value2A (x0 x1 x2 x3 : Nat) : Nat :=
  let a := 0
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x1) x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x0) x0))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x0) x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul (Nat.mul 1 x1) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1 (Nat.mul 1 x0))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1 (Nat.mul 1 x1))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 (Nat.mul (Nat.mul 1 x2) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1 1)
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 (Nat.mul (Nat.mul 1 x0) x1))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 (Nat.mul 1 x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x1) x1))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1 (Nat.mul (Nat.mul 1 x0) x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2 (Nat.mul (Nat.mul 1 x2) x3))
  a

def best2A (x0 x1 x2 x3 : Nat) := topDigit (value2A u x0 x1 x2 x3) u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1

def value3A (x0 x1 x2 x3 : Nat) : Nat :=
  let a := 0
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x0))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x1))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1)
  a

def best3A (x0 x1 x2 x3 : Nat) := topDigit (value3A u x0 x1 x2 x3) u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

def direct (coeff : Coeff) (K : Consts) (y : List Nat) :=
  match y, K.shape with
  | [p,q,r,s,t,u,v,w,x,z],[r',s',t',u',v',w',x',z'] =>
    let i := mx (mx (mx (mx 0 r) s) t) u
    let j := mx (mx 0 v) w
    let h := Nat.add (rounded (amountA coeff r s t u v w x z) 12)
      (Nat.mul (Nat.mul (Nat.add p q) K.weight) (Nat.pow K.unit 3))
    let scale := scale4 (argument K h 1 (best1A coeff i j x z)) (argument K h 2 (best2A coeff i j x z))
      (argument K h 3 (best3A coeff i j x z)) (argument K h 4 (best4 coeff [i,j,x,z]))
    let first := fun i => rounded (Nat.mul (Nat.mul (Nat.mul i K.alpha) K.weight) (Nat.pow K.unit 3)) h
    let rest := fun i j => rounded (Nat.mul (Nat.mul i j) scale) K.prices
    ([first p,first q,rest r' r,rest s' s,rest t' t,rest u' u,rest v' v,rest w' w,
      rest x' x,rest z' z],rounded (Nat.mul h K.cost) (Nat.mul K.weight (Nat.pow K.unit 4)))
  | _,_ => eval coeff K y

theorem direct_eq (K : Consts) (y : List Nat) : direct u K y = eval u K y := by
  unfold direct
  split
  · rename_i h
    simp only [eval,fixedPrice,h]
    rfl
  · rfl

#print axioms direct_eq
end Uniform2752InteriorBandPrice.Form93
