import Uniform2754LateProductRateSpec

/-! Integer checks for a complete triangle of lane splits. -/
namespace Uniform2754.LateProduct.Fast

def up (x s : ℕ) := (x + (2^s - 1)) >>> s

/-- A continuation, with 64 extra fractional bits beyond the 212 cost bits. -/
def lane (X P : ℕ) (C : Bool → ℕ) (j r : ℕ) :=
  let s := r/4
  let a := j-s
  let v := (read (C (decide (r%4 ≥ 2))) s * X^a) <<< 64
  if r%2 = 0 then up v (22*a) else up (v*P) (22*(a+1))

/-- Both outgoing flags share the power. Each has a plain and a premium lane. -/
def prices (X P : ℕ) (C : Bool → ℕ) (j s : ℕ) :=
  let a := j-s
  let y := X^a <<< 64
  let c0 := read (C false) s * y
  let c1 := read (C true) s * y
  up c0 (22*a) + (up (c0*P) (22*(a+1)) <<< 768) +
    (up c1 (22*a) <<< 1536) + (up (c1*P) (22*(a+1)) <<< 2304)

def vector (X P : ℕ) (C : Bool → ℕ) (j : ℕ) :=
  Raw.digits (fun s => prices X P C j s <<< (3072*s)) (j+1)

def fits (X P : ℕ) (C : Bool → ℕ) (j : ℕ) :=
  (List.range (4*(j+1))).all fun r => decide (lane X P C j r ≤ 2^336)

def safe (X P : ℕ) (C : Bool → ℕ) (n : ℕ) : Bool :=
  decide (X ≤ 2^23) && decide (P ≤ 2^24) &&
    (List.range (n+1)).all (fun s =>
      decide (read (C false) s ≤ 2^242) && decide (read (C true) s ≤ 2^242))

def entry (A : ℕ) (X P : ℕ) (C : Bool → ℕ) (j e : ℕ) :=
  let L := 4*(j+1)
  up (read (A * vector X P C j) (e*L+(L-1))) 368

def diagonal (A : ℕ) (X P : ℕ) (C : Bool → ℕ) (w k d : ℕ) :=
  let j := k+d
  let L := 4*(j+1)
  let z := A * vector X P C j
  Raw.digits (fun e => up (read z (e*L+(L-1))) 368 <<< (768*(e+w*(d-e)))) (d+1)

def run (A : Bank) (n u b k : ℕ) (i : Bool) (X P : ℕ) (C : Bool → ℕ) : Option ℕ :=
  let w := n-k+1
  if safe X P C n then
    some (Raw.digits (fun d => diagonal (A u b k d i) X P C w k d) w)
  else none

def zero (A : Bank) (_n u k X P : ℕ) (C : Bool → ℕ) : Option ℕ :=
  if safe X P C k then some (entry (A u 0 k 0 false) X P C k 0) else none

end Uniform2754.LateProduct.Fast
