import RetainBundle2752
import RetainTransition2752

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

structure Row where
  k : Nat
  x : Nat
  tx : Nat
  rem : Nat
  tag : Nat
  n : Nat
  inc : Bool
  seen : Bool
  deriving DecidableEq

def rowKey (q : Nat) (w : State) (i j : Bool) (n : Nat) : Row :=
  let r := min w.y (q-w.x-(w.k+n))
  ⟨w.k,w.x,w.tx,r,if r=0 then 0 else w.ty,n,i,j⟩

def Row.window (a : Row) : State := ⟨a.k,a.x,a.rem,0,a.tx,a.tag,0⟩

def rowIndex (a : Row) :=
  let counts := ((a.k*32+a.x)*32+a.rem)*32+a.n
  ((counts*4+a.tx)*4+a.tag)*4+a.inc.toNat*2+a.seen.toNat

def fitsVec (V : Vec) (cap : Nat) : Nat → Bool
  | 0 => true
  | n+1 => decide (V n ≤ cap) && fitsVec V cap n

theorem fitsVec_le (V : Vec) (cap n : Nat) (h : fitsVec V cap n = true)
    (e : Nat) (he : e < n) : V e ≤ cap := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [fitsVec, Bool.and_eq_true, decide_eq_true_eq] at h
    by_cases ha : e=n
    · exact ha.symm ▸ h.1
    · exact ih h.2 (by omega)

def basis (e : Nat) : Vec := fun j => if j=e then 1 else 0

def emitVec (u b q : Nat) (a : Row) (V : Vec) : Batch Output :=
  if a.k+a.x+a.n ≤ q then
    if fitsVec V (2^590) (a.n+1) then
      emitRow u b q a.n a.window a.inc a.seen V
    else if fitsVec V (2^1180-1) (a.n+1) then
      emitSplit u b q a.n a.window a.inc a.seen V
    else
      concat (fun e => scale (V e) (emitRow u b q a.n a.window a.inc a.seen (basis e)))
        (a.n+1)
  else []

def renderRows (u b q : Nat) := bundle rowIndex 26 (emitVec u b q)

end RetainPacked2752
