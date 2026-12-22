import Uniform2754LateProductRateBox
import Uniform2754LateProductRateCacheData

/-! Kernel tests for a column, split into the plain and reserved cases. -/
namespace Uniform2754.LateProduct.Fast.Box

def result (u b e l : ℕ) (i o : Bool) (t : ℕ) :=
  if 2 ≤ Alias29.PairLite.starts u b ∧ e ≠ 0 then 0 else eval u b e l i o t

def test (u b e : ℕ) (i : Bool) (t : ℕ) : Bool :=
  let row := fun o => (List.range (if b=0 then 1 else 29-e)).all fun l =>
    decide (cache u b e l i o t = (2^544, result u b e l i o t))
  row false && row true

structure Column (u b e : ℕ) (i : Bool) : Prop where
  plain : (test u b e i 0 && test u b e i 1) = true
  reserved : test u b e i 2 = true

structure Checked (e : ℕ) : Prop where
  a : Column 16 1 e false
  b : Column 32 1 e false
  c : Column 64 1 e false
  d : Column 64 2 e false
  f : Column 64 2 e true

end Uniform2754.LateProduct.Fast.Box
