import Std

/-! Small-import checks for the two packed late rate banks. -/
namespace Uniform2754.LateProduct.Fast.Bank

structure Table where
  heads : Nat → Nat
  body : Nat → Nat

def field (stream : Nat → Nat) (w j : Nat) :=
  (stream (j >>> 8) >>> (w * (j &&& 255))) &&& (2^w-1)

def decode (x : Nat) :=
  let q := x >>> 11
  if q < 2 then x else (2048 + (x &&& 2047)) <<< (q-1)

def read (T : Table) (pos s : Nat) :=
  let h := field T.heads 28 pos
  let a := (h >>> 5) &&& 31
  if a ≤ s ∧ s < a + (h &&& 31) then
    decode (field T.body 21 ((h >>> 10) + (s-a)))
  else 0

def tri (d : Nat) := d*(d+1)/2

def fine (f k e l : Nat) (i o : Bool) (t : Nat) :=
  let d := e+l
  let j := k+d
  let flags := 2*i.toNat + o.toNat
  if f = 0 then 8*k + 2*flags + t/2
  else if f < 6 then
    let rank := j*(j+1)*(j+2)/6 + tri d + e
    8*(29+(f-1)*286+rank) + 2*flags + t/2
  else 8*(29+5*286) + 4*((f-6)*1740 + 4*(tri d+e) + k) + flags

def pool (f k d : Nat) (i o : Bool) :=
  4*435*(f-1) + 4*(tri (k+d)+k) + 2*i.toNat + o.toNat

def check (T : Table) (pos : Nat) (rate : Nat → Nat) : Nat → Bool
  | 0 => true
  | m+1 => check T pos rate m && decide (rate m ≤ read T pos m)

theorem checked {T : Table} {pos n : Nat} {rate : Nat → Nat}
    (ok : check T pos rate n = true) : ∀ s < n, rate s ≤ read T pos s := by
  induction n with
  | zero => intro s hs; omega
  | succ m ih =>
    rw [check, Bool.and_eq_true, decide_eq_true_eq] at ok
    intro s hs
    by_cases h : s = m
    · exact h.symm ▸ ok.2
    exact ih ok.1 s (by omega)

end Uniform2754.LateProduct.Fast.Bank
