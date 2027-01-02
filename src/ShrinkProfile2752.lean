import Mathlib.Tactic.Eval
namespace ShrinkProfile2752
set_option autoImplicit false

def nextWord (w mask z : Nat) := if mask % 2 = 0 then z else z >>> w

def digit (w : Nat) : Nat → Nat → Nat → Nat
  | mask, z, 0 => if mask % 2 = 0 then 0 else z % (1 <<< w)
  | mask, z, i+1 => digit w (mask >>> 1) (nextWord w mask z) i

def series (x : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r+1 => f 0 + x * series x (fun j => f (j+1)) r

def scan (s w : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, _, _ => (0,0)
  | r+1, mask, z =>
    let a := digit w mask z 0
    let p := scan s w r (mask >>> 1) (nextWord w mask z)
    (a+p.1, a+(p.2 <<< (2*s)))

def restore (s r g w mask z : Nat) :=
  let p := scan s w r mask z
  (2*g*p.1, g*(1+(1 <<< s))*p.2)

theorem scan_eq (s w r mask z : Nat) :
    scan s w r mask z =
      (series 1 (digit w mask z) r, series (2^(2*s)) (digit w mask z) r) := by
  induction r generalizing mask z with
  | zero => rfl
  | succ r ih =>
    simp only [scan,ih,series,Nat.shiftLeft_eq,Nat.one_mul,digit]
    rw [Nat.mul_comm _ (2^(2*s))]

theorem restore_eq (s r g w mask z : Nat) :
    restore s r g w mask z =
      (2*g*series 1 (digit w mask z) r,
       g*(1+2^s)*series (2^(2*s)) (digit w mask z) r) := by
  simp only [restore,scan_eq,Nat.shiftLeft_eq,Nat.one_mul]

#print axioms scan_eq
#print axioms restore_eq
/-- Decode a base-91 printable-ASCII string (chars 35..91, 93..126) shifted left by `tz` bits. -/
def b91Nat (s : String) (tz : Nat) : Nat :=
  (s.foldl (fun acc c =>
    let n := c.toNat
    acc * 90 + (if n > 92 then n - 37 else if n > 45 then n - 36 else n - 35)) 0) <<< tz

end ShrinkProfile2752
