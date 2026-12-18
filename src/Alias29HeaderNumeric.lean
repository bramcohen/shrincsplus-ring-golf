import Mathlib.Data.Nat.Choose.Basic
import Alias29HeaderWeights
namespace Alias29.Header.Price
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option exponentiation.threshold 100000
def R := 2^40
def lo := 1102492706219
def hi := 1102492706220
def divUp (x y : ℕ) := (x+y-1)/y
def powUp (i : ℕ) :=
  divUp (hi^(i%256)*R*2^(i/256)) (R^(i%256))
def expU (q t v : ℕ) := powUp (divUp (t*v) (4*weight q 6))
def g (q b : ℕ) := (List.range 5).foldl (fun a k =>
    a + weight q (7+k)*min b (2^(k+1))) 0
def m (q b : ℕ) := b*((List.range 5).foldl (fun a k =>
    a + 2^(k+7)*weight q (7+k)) (66*weight q 6))
def lim (q b : ℕ) := g q b + 2*weight q 6
def extra (q b t : ℕ) := (List.range 3).foldl (fun a k =>
    a + (b*2^k-1)*(expU q t (2*weight q (k+1))-R)) 0
def fringe (q b t : ℕ) := (List.range 3).foldl (fun a k =>
    a + 2*(expU q t (weight q (k+1))-R)) (b*16*(expU q t (2*weight q 5)-R) + b*8*(expU q t (2*weight q 4)-R))
def B (q u b t : ℕ) :=
  let l := expU q t (lim q b)
  (u-1)*R/u + divUp ((l-R)*m q b) (2048*lim q b) +
    divUp (expU q t (g q b)*extra q b t+l*fringe q b t) (2048*R)
def target (q h e : ℕ) :=
  let b := 32-2*h-e
  weight q 0*b - g q b*(h+e) - e*2*weight q 6
def avoid (n u : ℕ) := divUp ((u-1)^n*2^200) (u^n)
def price (q u h e t : ℕ) :=
  let b := 32-2*h-e
  let n := q-(h+e)
  let s := t*target q h e/(4*weight q 6)
  if h+e > q then 0 else if b = 0 then avoid n u
  else divUp (B q u b t ^ n * 2^200 * R^(s%256)) (R^n * 2^(s/256) * lo^(s%256))
theorem root_checked : lo^256 < 2*R^256 ∧ 2*R^256 < hi^256 := by decide +kernel

def row (q : ℕ) (t : ℕ → ℕ → ℕ) := divUp
  (((List.range 16).flatMap fun h => (List.range 3).map fun e =>
     Nat.choose 15 h * Nat.choose 2 e * q.descFactorial (h+e) *
       price q 64 h e (t h e) * 2048^(17-h-e)).sum) (2048^17)
end Alias29.Header.Price
