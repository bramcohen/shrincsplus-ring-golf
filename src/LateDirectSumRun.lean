import LateDirectEndRun

namespace Uniform2754.LateProduct.Fast.Bank.Run.Ends

abbrev Tail := Bool → Nat → Nat → Nat

def front (F : Table) (f n k : Nat) (i : Bool) (J : Tail) (d e : Nat) :=
  let l := d-e
  let j := k+e+l
  let g := fun o => slice F (Uniform2754.LateProduct.Fast.Bank.fine f k e l i o 0) 29 (J o j)
  if j ≤ n then g true + g false else 0

def mass (k d : Nat) :=
  let t := total (fun h => if 2*h ≤ d then
    32400^k * (20*32400*32400)^h * (d^(2*h) * (16*32400)^(d-2*h)) else 0) 5
  16 * (2025 * (16 * (4 * (16 * t))))

def back (P : Table) (f n k : Nat) (i : Bool) (J : Tail) (V : Nat → Nat) (d : Nat) :=
  if k+d < 9 then
    if k+d ≤ n then slice P (Uniform2754.LateProduct.Fast.Bank.pool f k d i false) 29
        (J false (k+d)) else 0
  else if k+d ≤ n then mass k d * V (k+d) else 0

def upper (P : Table) (f b n k c : Nat) (i : Bool) (J : Tail) (V : Nat → Nat)
    (grid : Nat → Nat) :=
  arg ((grid 1).log2+1) fun bits =>
  arg (grid (2^bits)) fun Z =>
  total (fun d => if c ≤ d then
    times (digit Z bits d * (den 16 b ^ (n-d) * (16*radix b)^(n-(k+d))))
      (back P f n k i J V d)
    else 0) (n+1)

def lower (F : Table) (f b n k c : Nat) (i : Bool) (J : Tail) (grid : Nat → Nat → Nat) :=
  arg ((grid 1 1).log2+1) fun bits =>
  arg (grid (2^(bits*(c+1))) (2^(bits*c))) fun Z =>
    low (den 16 b) (16*radix b) n k c bits Z (front F f n k i J)

def wide (b n k r E : Nat) :=
  let h := min 2 r
  item true E 0 (band (den 16 b) 0 4)^h *
    (item true E 0 (band (den 16 b) 0 1)^(r-h) *
      item true E 0 (fun _ => num 16 b)^(n-k-r))

def other (T : Ends) (P : Table) (b n : Nat) (i : Bool) (k r f : Nat) :=
  upper P (6+f) b n k 0 i (fun _ => T.base n f r) (T.peak n f r) (wide b n k r)

def kept (T : Ends) (R : Prices) (b n : Nat) (i : Bool) (w : State) (f : Nat) :=
  let c := limit n-w.k
  let J := T.price n f w
  lower R.fine (6+f) b n w.k c i J (fun E Z => grid false E Z 16 b n 3 w) +
    upper R.pool (6+f) b n w.k c i J (T.peak n f (w.x+w.y+w.z))
      (fun E => grid true E 0 16 b n 3 w)

def sum4 (g : Nat → Nat) := (g 0 + g 1) + (g 2 + g 3)

def tests (T : Ends) (R : Prices) (A : Charges) (K : Directory) (M : Map) (b n : Nat) :=
  A.pooledTest n (fun i k r => sum4 (T.other R.pool b n i k r)) &&
    A.detailTest K M n (fun i w => sum4 (T.kept R b n i w))

end Uniform2754.LateProduct.Fast.Bank.Run.Ends
