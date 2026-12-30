import Alias29IntegerRun

/-! Shrink2752.md, Load candidate with seven lanes. -/
namespace Alias29.Integer.ShrinkLoad2752
set_option autoImplicit false

def takeLane (v i : Nat) := (v >>> (256*i)) % (1 <<< 256)

def timesLinear (b v : Nat) : Nat → Nat
  | 0 => v
  | m+1 => (timesLinear b v m * (1+(b <<< 256))) % (1 <<< 1792)

def triangle (n y z ty tz p D : Nat) : Array Nat :=
  let f := fun x t => timesLinear (D/1024) (timesLinear (D/2048) 1 (x-t)) t
  let Y := f y ty
  let Z := timesLinear p (f z tz) n
  (Array.range 7).map fun a =>
    Y * summ (fun j => (takeLane Z (a+j)*choose (a+j) a) <<< (256*j)) (7-a)

def address (r y z ty tz b : Nat) :=
  r+11*(y+11*(z+11*(ty+2*(tz+2*b))))

def bucket (j : Nat) := if j ≤ 2 then 0 else if j = 3 then 1 else if j = 4 then 2 else 3

def recover (v : Nat) :=
  (v%11, v/11%11, v/121%11, v/1331%2, v/2662%2, v/5324)

theorem recover_address (r y z ty tz b : Nat)
    (hr : r ≤ 10) (hy : y ≤ 10) (hz : z ≤ 10) (ht : ty ≤ 1) (hu : tz ≤ 1) :
    recover (address r y z ty tz b) = (r,y,z,ty,tz,b) := by
  simp only [recover, address, Prod.mk.injEq]
  omega

#print axioms recover_address
end Alias29.Integer.ShrinkLoad2752
