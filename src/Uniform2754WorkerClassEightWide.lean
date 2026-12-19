import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.GroupWithZero.Nat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Wide

def width (h : ℕ) : ℤ := 2^h

def radix : ℕ := 2^280

def left (r : ℤ) (i : ℕ) :=
  let d := width (11-i-1)
  let x := (r+d)/(2*d)
  max 0 ((2*x-1)*d)

def right (r : ℤ) (i : ℕ) :=
  let d := width (11-i-1)
  let x := (r+d)/(2*d)
  min (width 11) ((2*x+1)*d)

def legal (l r : ℤ) (i : ℕ) := l < left r i ∧ left r i ≤ r ∧ r < right r i
instance (l r : ℤ) (i : ℕ) : Decidable (legal l r i) := by unfold legal; infer_instance

def count : ℕ → ℤ → ℤ → ℕ
  | 0, _, r => if r = width 11 then 1 else 0
  | n+1, l, r => ((List.range 11).map fun i =>
      if legal l r i then count n r (right r i) else 0).sum

-- Force the right boundary to a canonical key so equal suffixes share work.
def lookup (r : ℤ) (f : ℤ → ℕ) : ℕ :=
  match r with
  | .ofNat 0 => f 0
  | .ofNat (n+1) => f (.ofNat (n+1))
  | .negSucc n => f (.negSucc n)

def levels (f : ℕ → ℕ) : ℕ :=
  f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + 0))))))))))

abbrev Row := ℤ → ℤ → ℕ

def step (next : Row) (l r : ℤ) : ℕ :=
  (if r = width 11 then 1 else 0) + radix * levels (fun i =>
    if legal l r i then lookup (right r i) (next r) % radix^79 else 0)

def block : ℕ → ℤ → Row → Row
  | 0, lo, next => fun l r => if lo < r then next l r else step next l r
  | n+1, lo, next =>
    let mid := lo + 2^n
    let upper := block n mid next
    fun l r => if mid ≤ r then upper l r else block n lo upper l r

def sweep := block 11 0 (fun _ _ => 1) (-1) 0

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Wide
