import Uniform2752InteriorBandWindows
import Uniform2752InteriorBandFixedPrice
import Uniform2752InteriorBandCoeff

/-! Fixed layout of 93 merged fees, obtained from load 4, coverage 245.
The key order is checked when grouping. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandPrice.Form93
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable (u : Coeff)

def fees : List Fee := [
  (([],0,1),u.1.1),
  (([],0,2),u.1.2.1),
  (([],1,1),u.1.2.2.1),
  (([],1,2),u.1.2.2.2.1),
  (([],0,3),u.1.2.2.2.2.1),
  (([],1,3),u.1.2.2.2.2.2.1),
  (([],0,4),u.1.2.2.2.2.2.2.1),
  (([],1,4),u.1.2.2.2.2.2.2.2.1),
  (([],2,1),u.1.2.2.2.2.2.2.2.2.1),
  (([],2,2),u.1.2.2.2.2.2.2.2.2.2),
  (([],2,3),u.2.1.1),
  (([],2,4),u.2.1.2.1),
  (([],3,1),u.2.1.2.2.1),
  (([],3,2),u.2.1.2.2.2.1),
  (([],3,3),u.2.1.2.2.2.2.1),
  (([],3,4),u.2.1.2.2.2.2.2.1),
  (([],4,1),u.2.1.2.2.2.2.2.2.1),
  (([],4,2),u.2.1.2.2.2.2.2.2.2.1),
  (([],4,3),u.2.1.2.2.2.2.2.2.2.2.1),
  (([],4,4),u.2.1.2.2.2.2.2.2.2.2.2),
  (([],5,1),u.2.2.1.1),
  (([],5,2),u.2.2.1.2.1),
  (([],5,3),u.2.2.1.2.2.1),
  (([],5,4),u.2.2.1.2.2.2.1),
  (([6],0,1),u.2.2.1.2.2.2.2.1),
  (([6],0,2),u.2.2.1.2.2.2.2.2.1),
  (([6],1,1),u.2.2.1.2.2.2.2.2.2.1),
  (([6],1,2),u.2.2.1.2.2.2.2.2.2.2.1),
  (([6],0,3),u.2.2.1.2.2.2.2.2.2.2.2.1),
  (([6],1,3),u.2.2.1.2.2.2.2.2.2.2.2.2),
  (([6],2,1),u.2.2.2.1.1),
  (([6],2,2),u.2.2.2.1.2.1),
  (([6],2,3),u.2.2.2.1.2.2.1),
  (([6],3,1),u.2.2.2.1.2.2.2.1),
  (([6],3,2),u.2.2.2.1.2.2.2.2.1),
  (([6],3,3),u.2.2.2.1.2.2.2.2.2.1),
  (([6],4,1),u.2.2.2.1.2.2.2.2.2.2.1),
  (([6],4,2),u.2.2.2.1.2.2.2.2.2.2.2.1),
  (([6],4,3),u.2.2.2.1.2.2.2.2.2.2.2.2.1),
  (([6],5,1),u.2.2.2.1.2.2.2.2.2.2.2.2.2),
  (([6],5,2),u.2.2.2.2.1.1),
  (([6],5,3),u.2.2.2.2.1.2.1),
  (([6, 6],0,1),u.2.2.2.2.1.2.2.1),
  (([6, 6],0,2),u.2.2.2.2.1.2.2.2.1),
  (([6, 6],1,1),u.2.2.2.2.1.2.2.2.2.1),
  (([6, 6],1,2),u.2.2.2.2.1.2.2.2.2.2.1),
  (([6, 6],2,1),u.2.2.2.2.1.2.2.2.2.2.2.1),
  (([6, 6],2,2),u.2.2.2.2.1.2.2.2.2.2.2.2.1),
  (([6, 6],3,1),u.2.2.2.2.1.2.2.2.2.2.2.2.2.1),
  (([6, 6],3,2),u.2.2.2.2.1.2.2.2.2.2.2.2.2.2),
  (([6, 6],4,1),u.2.2.2.2.2.1.1),
  (([6, 6],4,2),u.2.2.2.2.2.1.2.1),
  (([6, 6],5,1),u.2.2.2.2.2.1.2.2.1),
  (([6, 6],5,2),u.2.2.2.2.2.1.2.2.2.1),
  (([6, 6, 6],0,1),u.2.2.2.2.2.1.2.2.2.2.1),
  (([6, 6, 6],1,1),u.2.2.2.2.2.1.2.2.2.2.2.1),
  (([6, 6, 6],2,1),u.2.2.2.2.2.1.2.2.2.2.2.2.1),
  (([6, 6, 6],3,1),u.2.2.2.2.2.1.2.2.2.2.2.2.2.1),
  (([6, 6, 6],4,1),u.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1),
  (([6, 6, 6],5,1),u.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2),
  (([6, 6, 6, 6],0,0),u.2.2.2.2.2.2.1.1),
  (([7],0,1),u.2.2.2.2.2.2.1.2.1),
  (([7],0,2),u.2.2.2.2.2.2.1.2.2.1),
  (([7],1,1),u.2.2.2.2.2.2.1.2.2.2.1),
  (([7],1,2),u.2.2.2.2.2.2.1.2.2.2.2.1),
  (([7],0,3),u.2.2.2.2.2.2.1.2.2.2.2.2.1),
  (([7],1,3),u.2.2.2.2.2.2.1.2.2.2.2.2.2.1),
  (([7],2,1),u.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1),
  (([7],2,2),u.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1),
  (([7],2,3),u.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2),
  (([7],3,1),u.2.2.2.2.2.2.2.1.1),
  (([7],3,2),u.2.2.2.2.2.2.2.1.2.1),
  (([7],3,3),u.2.2.2.2.2.2.2.1.2.2.1),
  (([7],4,1),u.2.2.2.2.2.2.2.1.2.2.2.1),
  (([7],4,2),u.2.2.2.2.2.2.2.1.2.2.2.2.1),
  (([7],4,3),u.2.2.2.2.2.2.2.1.2.2.2.2.2.1),
  (([7],5,1),u.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1),
  (([7],5,2),u.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1),
  (([7],5,3),u.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1),
  (([6, 7],0,1),u.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2),
  (([6, 7],0,2),u.2.2.2.2.2.2.2.2.1.1),
  (([6, 7],1,1),u.2.2.2.2.2.2.2.2.1.2.1),
  (([6, 7],1,2),u.2.2.2.2.2.2.2.2.1.2.2.1),
  (([6, 7],2,1),u.2.2.2.2.2.2.2.2.1.2.2.2.1),
  (([6, 7],2,2),u.2.2.2.2.2.2.2.2.1.2.2.2.2.1),
  (([6, 7],3,1),u.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1),
  (([6, 7],3,2),u.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1),
  (([6, 7],4,1),u.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1),
  (([6, 7],4,2),u.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1),
  (([6, 7],5,1),u.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2),
  (([6, 7],5,2),u.2.2.2.2.2.2.2.2.2.1.1),
  (([6, 6, 7],0,0),u.2.2.2.2.2.2.2.2.2.1.2.1),
  (([7, 7],0,0),u.2.2.2.2.2.2.2.2.2.1.2.2.1)]

def amount (v : List Nat) : Nat :=
  let x0 := v.getD 0 0
  let x1 := v.getD 1 0
  let x2 := v.getD 2 0
  let x3 := v.getD 3 0
  let x4 := v.getD 4 0
  let x5 := v.getD 5 0
  let x6 := v.getD 6 0
  let x7 := v.getD 7 0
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

theorem amount_eq : amount u = feeFold (fees u) := by rfl

def terms1 : List (List Nat × Nat) := [
  ([],u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1),
  ([0, 0, 0],u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1),
  ([0, 1],u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1),
  ([0, 0, 1],u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1),
  ([0, 1, 2],u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2),
  ([0, 0],u.2.2.2.2.2.2.2.2.2.2.1.1),
  ([0, 0, 2],u.2.2.2.2.2.2.2.2.2.2.1.2.1),
  ([0, 0, 3],u.2.2.2.2.2.2.2.2.2.2.1.2.2.1),
  ([2, 2, 2],u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1),
  ([2, 3],u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1),
  ([1, 3],u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1),
  ([0, 2],u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1),
  ([0, 2, 2],u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1),
  ([2, 2],u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1),
  ([3],u.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2),
  ([0, 1, 1],u.2.2.2.2.2.2.2.2.2.2.2.1.1),
  ([1, 1, 3],u.2.2.2.2.2.2.2.2.2.2.2.1.2.1),
  ([0],u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1),
  ([0, 1, 3],u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1),
  ([1, 1, 1],u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1),
  ([1, 2],u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1),
  ([1, 2, 2],u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1),
  ([1],u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1),
  ([0, 2, 3],u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1),
  ([1, 1],u.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2),
  ([1, 1, 2],u.2.2.2.2.2.2.2.2.2.2.2.2.1.1),
  ([0, 3],u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1),
  ([2],u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1),
  ([1, 2, 3],u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1)]

def col1 : Column := ⟨u.2.2.2.2.2.2.2.2.2.1.2.2.2.1,u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1,terms1 u⟩

def value1 (v : List Nat) : Nat :=
  let x0 := v.getD 0 0
  let x1 := v.getD 1 0
  let x2 := v.getD 2 0
  let x3 := v.getD 3 0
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

def best1 (v : List Nat) := topDigit (value1 u v) u.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1 u.2.2.2.2.2.2.2.2.2.1.2.2.2.1

theorem best1_eq : best1 u = unpackMax (col1 u) := by
  funext x
  unfold best1
  rw [topDigit_eq]
  exact fromColumn (col1 u) x

def terms2 : List (List Nat × Nat) := [
  ([1, 3],u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1),
  ([0, 0],u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1),
  ([0, 3],u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1),
  ([1, 2],u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2),
  ([0],u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.1),
  ([1],u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.1),
  ([2, 2],u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1),
  ([],u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.1),
  ([0, 1],u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1),
  ([2],u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1),
  ([1, 1],u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.1),
  ([0, 2],u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.1),
  ([3],u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.1),
  ([2, 3],u.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.2.2.2.2)]

def col2 : Column := ⟨u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1,u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1,terms2 u⟩

def value2 (v : List Nat) : Nat :=
  let x0 := v.getD 0 0
  let x1 := v.getD 1 0
  let x2 := v.getD 2 0
  let x3 := v.getD 3 0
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

def best2 (v : List Nat) := topDigit (value2 u v) u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.2.1 u.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.2.2.1

theorem best2_eq : best2 u = unpackMax (col2 u) := by
  funext x
  unfold best2
  rw [topDigit_eq]
  exact fromColumn (col2 u) x

def terms3 : List (List Nat × Nat) := [
  ([0],u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
  ([1],u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
  ([3],u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
  ([2],u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1),
  ([],u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)]

def col3 : Column := ⟨u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,terms3 u⟩

def value3 (v : List Nat) : Nat :=
  let x0 := v.getD 0 0
  let x1 := v.getD 1 0
  let x2 := v.getD 2 0
  let x3 := v.getD 3 0
  let a := 0
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x0))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x1))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x3))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (Nat.mul 1 x2))
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 1)
  a

def best3 (v : List Nat) := topDigit (value3 u v) u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem best3_eq : best3 u = unpackMax (col3 u) := by
  funext x
  unfold best3
  rw [topDigit_eq]
  exact fromColumn (col3 u) x

def terms4 : List (List Nat × Nat) := [
  ([],u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)]

def col4 : Column := ⟨u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,terms4 u⟩

def value4 (_v : List Nat) : Nat :=
  let a := 0
  let a := Nat.add a (Nat.mul u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 1)
  a

def best4 (v : List Nat) := topDigit (value4 u v) u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 u.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem best4_eq : best4 u = unpackMax (col4 u) := by
  funext x
  unfold best4
  rw [topDigit_eq]
  exact fromColumn (col4 u) x

def expand : Tariff := ⟨fees u,[col1 u,col2 u,col3 u,col4 u]⟩

def eval (K : Consts) :=
  fixedPrice K (amount u) (best1 u) (best2 u) (best3 u) (best4 u)

theorem eval_eq (K : Consts) (y : List Nat) : eval u K y = price K (expand u) y := by
  rw [eval,fixedPrice_eq,amount_eq,best1_eq,best2_eq,best3_eq,best4_eq]
  exact fromFour _ _ _ _ _ _ _

#print axioms eval_eq
end Uniform2752InteriorBandPrice.Form93
