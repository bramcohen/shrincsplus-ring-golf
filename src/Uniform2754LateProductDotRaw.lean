import Uniform2754LateProductRaw

/-! Exact integer contraction of the late product rows. Each row has a common
denominator, so only the final cost of a cell needs rounding. -/
namespace Uniform2754.LateProduct

namespace Dot

def scale : ℕ := 2^22
def base : ℕ := 2^768

def unit (b j : ℕ) := 4 * (16 * Alias29.FastRows.radix b)^(j+1)

def weight (X P c j t s : ℕ) :=
  (c / base^s % base) * X^(j-s) * scale^s * (if t = 0 then scale else P)

def total (u b k e l : ℕ) (i : Bool) (X P : ℕ) (C : Bool → ℕ) :=
  let j := k+e+l
  let part := fun o => Raw.digits (fun t =>
    Raw.digits (fun s => K u b k e l i o t s * weight X P (C o) j t s) (j+1)) 3
  part false + part true

def cell (u b k e l : ℕ) (i : Bool) (X P : ℕ) (C : Bool → ℕ) :=
  let j := k+e+l
  let den := unit b j * scale^(j+1)
  (total u b k e l i X P C + den - 1) / den

def pack (m : ℕ) (f : ℕ → ℕ) : Option ℕ :=
  if (List.range m).all (fun r => decide (f r < base)) then
    some (Raw.digits (fun r => f r * base^r) m)
  else none

def entry (u b k w : ℕ) (i : Bool) (X P : ℕ) (C : Bool → ℕ) (r : ℕ) :=
  let e := r % w
  let l := r / w
  if e+l < w then cell u b k e l i X P C else 0

end Dot

def dot (n u b k : ℕ) (i : Bool) (X P : ℕ) (C : Bool → ℕ) : Option ℕ :=
  let w := n-k+1
  Dot.pack (w*w) (Dot.entry u b k w i X P C)

def dotZero (_n u k X P : ℕ) (C : Bool → ℕ) : Option ℕ :=
  Dot.pack 1 (fun _ => Dot.cell u 0 k 0 0 false X P C)

end Uniform2754.LateProduct
