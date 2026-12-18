import Uniform2754ChainWarmProofTraceLagRaw
namespace WarmCore.Intake.Light.Lag
open WarmCore.Token
set_option maxHeartbeats 50000000
set_option maxRecDepth 35000

def route (g c G C b n : Nat) (f : Nat → Nat → Nat → Nat → Nat) : Nat :=
  accumulate (fun u => accumulate (fun v =>
    if u+v ≤ n then
      accumulate (fun z => accumulate (fun w =>
        if u+v+(z+w) ≤ n ∧ n-(u+v+(z+w)) ≤ b then
          comb G u * 4^u * (comb (g-G) v * 2^v) * (comb C z * 4^z) * (comb (c-C) w * 2^w) *
            comb b (n-(u+v+(z+w))) * f (u+v) u (z+w) z
        else 0) (c-C+1)) (C+1)
    else 0) (g-G+1)) (G+1)

def slots : List (Nat × Nat) → Nat
  | [] => 0
  | x::xs => x.1 + slots xs

def poly : List (Nat × Nat) → Nat → Nat
  | [],a => if a=0 then 1 else 0
  | x::xs,a => accumulate (fun i =>
      if i ≤ a then comb x.1 i * x.2^i * poly xs (a-i) else 0) (x.1+1)

def aging (N r A o D p lag : Nat) :=
  let back := [(D,4),(o-D,2),(N-r-o,1)]
  if lag ≤ r ∧ r-lag ≤ p ∧ p-(r-lag) ≤ slots back then
    poly [(A,4),(r-A,2)] (r-lag) * poly back (p-(r-lag))
  else 0

def late (q count i g c F G C p lag a h d : Nat) :=
  route i g F G (q-(count+i+g)) a fun t u b z =>
    if t=h then
      let r := i-t
      let N := q-(count+a)
      let o := min (N-r) (if d≤1 then g-b+c else g-b)
      let D := min o (if d≤1 then G-z+C else G-z)
      aging N r (F-u) o D p lag
    else 0

def price (B : Cube) (m count n t j : Nat) :=
  let i := 2*m*(count+1)+2*j
  amount (B count n t) i + (if j=count then 0 else amount (B count n t) (i+1))

def early (B : Cube) (q d m count p lag j a h : Nat) (s : Point) :=
  let n := count-s.k
  if s.k ≤ count ∧ n < 26 then
    route s.g s.c s.G s.C (q-(s.k+s.i+s.g+s.c)) n fun t u b z =>
      price B m count n t j * late q count s.i (s.g-t) (s.c-b) s.F (s.G-u) (s.C-z) p lag a h d
  else 0

def cost (B : Cube) (q d m count p lag j a h : Nat) (R : List (Point × Nat)) :=
  (R.map (fun v => v.2 * early B q d m count p lag j a h v.1)).sum
