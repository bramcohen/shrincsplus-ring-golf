import Uniform2754LateProductDotRaw

/-! Specification of a packed rate word for fixed k and total lane degree d.
The splits are stored in increasing order of e. The lanes within each split
are reversed so that a product with the continuation vector aligns them. -/
namespace Uniform2754.LateProduct.Fast

abbrev Bank := ℕ → ℕ → ℕ → ℕ → Bool → ℕ

def read (A j : ℕ) := (A >>> (768*j)) &&& (2^768-1)

def count (u b k d e : ℕ) (i : Bool) (r : ℕ) :=
  let o := decide (r%4 ≥ 2)
  let f := fun t => K u b k e (d-e) i o t (r/4)
  if r%2 = 0 then f 0 else f 1 + f 2

def RateOK (u b k d : ℕ) (i : Bool) (A : ℕ) : Prop :=
  let L := 4*(k+d+1)
  A < 2^(768*((d+1)*L)) ∧
    ∀ e < d+1, ∀ r < L,
      let v := read A (e*L+(L-1-r))
      v ≤ 2^408 ∧ count u b k d e i r * 2^320 ≤ v * Dot.unit b (k+d)

end Uniform2754.LateProduct.Fast
