import Uniform2754LateProductRateBox
import Uniform2754LateProductWideNat

namespace Uniform2754.LateProduct.Fast.Tail
abbrev Line := ℕ → Bool → Bool → ℕ → ℕ

def test (e : ℕ) (A : Line) (i : Bool) (t : ℕ) : Bool :=
  let row := fun o => (List.range (11-e)).all fun l =>
    decide (A l i o t = Box.eval 16 8 e l i o t % Fold.B^(11-(e+l)))
  row false && row true

def Valid (e : ℕ) (A : Line) :=
  ∀ (i : Bool) (t : ℕ), t < 3 → test e A i t = true

end Uniform2754.LateProduct.Fast.Tail
