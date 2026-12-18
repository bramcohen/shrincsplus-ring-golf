import Uniform2754ChainWarmProofTraceLagChannels
namespace WarmCore.Intake.Light.Lag
open WarmCore.Token

def focus (g c G C b n h : Nat) (f : Nat → Nat → Nat → Nat) :=
  if h ≤ n then
    accumulate (fun u =>
      let v := h-u
      if u ≤ h ∧ v ≤ g-G then
        accumulate (fun z => accumulate (fun w =>
          if h+(z+w) ≤ n ∧ n-(h+(z+w)) ≤ b then
            comb G u * 4^u * (comb (g-G) v * 2^v) * (comb C z * 4^z) * (comb (c-C) w * 2^w) *
              comb b (n-(h+(z+w))) * f u (z+w) z
          else 0) (min (c-C) (n-h-z)+1)) (min C (n-h)+1)
      else 0) (G+1)
  else 0

def focusedLate (x y q count i g c F G C a h d : Nat) :=
  focus i g F G (q-(count+i+g)) a h fun u b z =>
    let r := i-h
    let N := q-(count+a)
    let o := min (N-r) (if d≤1 then g-b+c else g-b)
    let D := min o (if d≤1 then G-z+C else G-z)
    if F-u ≤ r ∧ r ≤ N then fingerprint x y N r (F-u) o D else expanded x y N r (F-u) o D

def focusedEarly (x y q d count a h : Nat) (B : PriceBook) (s : Point) :=
  let n := count-s.k
  if s.k ≤ count ∧ n < 26 then
    route s.g s.c s.G s.C (q-(s.k+s.i+s.g+s.c)) n fun t u b z =>
      B n t * focusedLate x y q count s.i (s.g-t) (s.c-b) s.F (s.G-u) (s.C-z) a h d
  else 0

def focusedBeam (q d count a h : Nat) (R : List (Point × Nat)) (y radix T : Nat) :=
  (R.map (fun v => v.2 * focusedEarly radix y q d count a h (fun _ t => T^t) v.1)).sum

def focusedGather (B : Cube) (q d count a h : Nat) (R : List (Point × Nat)) (k r y radix : Nat) :=
  let n := count-k
  let T := radix^(q-(count+a)+1)
  let z := focusedBeam q d count a h R y radix T
  accumulate (fun t => (z/T^t%T) * packet B count r T n t) (n+1)
