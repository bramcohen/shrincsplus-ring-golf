import Uniform2754ChainWarmProofTraceLagBatch
namespace WarmCore.Intake.Light.Lag

def fingerprint (x y N r A o D : Nat) :=
  (4*x+y)^A * (2*x+y)^(r-A) * (4*x+1)^D * (2*x+1)^(o-D) * (x+1)^(N-r-o)

def expanded (x y N r A o D : Nat) :=
  Token.accumulate (fun lag => Token.accumulate (fun p =>
    aging N r A o D p lag * (x^p * y^lag)) (N+1)) (N+1)

def latePack (x y q count i g c F G C a h d : Nat) :=
  route i g F G (q-(count+i+g)) a fun t u b z =>
    if t=h then
      let r := i-t
      let N := q-(count+a)
      let o := min (N-r) (if d≤1 then g-b+c else g-b)
      let D := min o (if d≤1 then G-z+C else G-z)
      if F-u ≤ r ∧ r ≤ N then fingerprint x y N r (F-u) o D else expanded x y N r (F-u) o D
    else 0

def earlyPack (x y : Nat) (q d count a h : Nat) (B : PriceBook) (s : Point) :=
  let n := count-s.k
  if s.k ≤ count ∧ n < 26 then
    route s.g s.c s.G s.C (q-(s.k+s.i+s.g+s.c)) n fun t u b z =>
      B n t * latePack x y q count s.i (s.g-t) (s.c-b) s.F (s.G-u) (s.C-z) a h d
  else 0

def bundle (B : Cube) (q d count a h : Nat) (R : List (Point × Nat)) (r radix : Nat) :=
  let x := radix^r
  let y := x^(q-(count+a)+1)
  (R.map (fun v => v.2 * earlyPack x y q d count a h (packet B count r radix) v.1)).sum
