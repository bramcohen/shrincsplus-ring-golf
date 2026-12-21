/-!
UNTESTED (not built by the author).

Init-only numeric layer for the joined replay: the scalar transition cost `costN` as a plain function on natural
numbers, with the caller supplying the packed matrix word `W`, the arrival weights `M` and the continuation `F`.
No project import and no Mathlib import, so a check module that imports only this file stays small.
`Uniform2754LightCostBridge` proves that the heavy `slicedCost` equals `costN` on the corresponding data.

* `sumTo f n = f 0 + ... + f (n-1)`, by structural recursion (kernel friendly);
* `billN q n M W s hb t = sumTo (fun e => M (e + (q+1)*(n-e)) * W e (n-e) s hb t) (n+1)`;
* `costN D R q k x n M W F`: `D^(q-n) * R^(q-(k+n))` times the sum over the age `s`, outgoing bit `hb` (0 or 1)
  and tag `t` (0..3) of `billN * F hb s (if s = k+n then 0 else t)`, and `0` when `k+x+n > q`.
-/
namespace Uniform2754.LightCost

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sumTo f n + f n

def billN (q n : Nat) (M : Nat → Nat) (W : Nat → Nat → Nat → Nat → Nat → Nat) (s hb t : Nat) : Nat :=
  sumTo (fun e => M (e + (q+1)*(n-e)) * W e (n-e) s hb t) (n+1)

def costN (D R q k x n : Nat) (M : Nat → Nat) (W : Nat → Nat → Nat → Nat → Nat → Nat)
    (F : Nat → Nat → Nat → Nat) : Nat :=
  if k + x + n ≤ q then
    D^(q-n) * R^(q-(k+n)) *
      sumTo (fun s => sumTo (fun hb => sumTo (fun t =>
        billN q n M W s hb t * F hb s (if s = k+n then 0 else t)) 4) 2) (k+n+1)
  else 0


/-! Mask arithmetic.  A mask `d : Finset (Fin 4)` is coded by `d < 16`, bit `i` set iff `i ∈ d`. -/

def pendingN (d : Nat) : Nat := (d / 8) % 2

def needN (inc d : Nat) : Nat := (d * 2) % 16 + inc

def paidN (seen d : Nat) : Bool := seen == 1 || d != 0

def portionN (nonempty : Bool) (P T : Nat) (F : Nat → Nat) : Nat :=
  if nonempty then 2*T*F 3 + (P-T)*F 2 else 8*T*F 0 + 4*(P-T)*F 1

/-- The mode word of a window, from a supplied table `U i v d s` of unit coefficients
(`i` incoming bit, `v` flag, `d` mask code, `s` age). -/
def modeWordN (U : Nat → Nat → Nat → Nat → Nat) (i j s h t : Nat) : Nat :=
  sumTo (fun d =>
    if pendingN d == h && paidN j d then
      portionN (needN i d != 0) (U i 0 d s) (U i 1 d s) (fun r => if r == t then 1 else 0)
    else 0) 16

theorem sumTo_zero (f : Nat → Nat) : sumTo f 0 = 0 := rfl

theorem sumTo_succ (f : Nat → Nat) (n : Nat) : sumTo f (n+1) = sumTo f n + f n := rfl

#print axioms sumTo_zero
#print axioms sumTo_succ
#print axioms modeWordN

end Uniform2754.LightCost
