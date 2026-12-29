import Uniform2752InteriorBandSieveRef

/-!
Reference forms of `fee`, `gaps()` and `bins(i)` of
docs/reduction/scripts/Uniform2754WorkerThreeEarlySieve.py, over the reference
`minimal`. Ages are shifted by one as in `Uniform2752InteriorBandSieveRef`:
`a1 = a + 1`, `z1 = z + 1`, so `eta = [a1 = 0] + [z1 = 0]` and the column is
`7·early + z1`. The sums run over the box `a1, z1 < 7`, `e < 3`, `g, d ≤ 128`,
which holds every key of `minimal` (`minimal_box` in
`Uniform2752InteriorBandSieveMinimalSparse`) and every length of `erasures`.

`bins i M eta low col` is the coefficient of column `col` in the row `low` of
`bins(i)[(M, eta)]`, and `0` where Python has no such row or column. The
sieve reads a row only through its coefficients, and its running maximum
depends on `low` alone, so a missing row and a row of zeros are alike to it.
-/

namespace Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveRef

def FAR : Nat := 13
def NEAR : Nat := 7

/-- `fee(a, z)`. -/
def fee (a1 z1 : Nat) : Nat := max FAR (2 ^ (a1 + 1) - 1) * max NEAR (2 ^ z1 - 1)

/-- Missing endpoints. -/
def eta (a1 z1 : Nat) : Nat := (if a1 = 0 then 1 else 0) + (if z1 = 0 then 1 else 0)

/-- The sum of `f` over the box of first ages, last ages and least ages. -/
def boxSum (f : Nat → Nat → Nat → Nat) : Nat :=
  ((List.range 7).map fun a1 => ((List.range 7).map fun z1 => ((List.range 3).map fun e => f a1 z1 e).sum).sum).sum

/-- `g ∈ gaps()[(m, eta)]`. -/
def gapHas (m eta' g : Nat) : Bool :=
  !(m == 3 && g == 0) &&
    (List.range 7).any fun a1 => (List.range 7).any fun z1 => (List.range 3).any fun e =>
      eta a1 z1 == eta' && minimal m g a1 z1 e != 0

/-- `gaps()[(m, eta)]`, ascending. -/
def gapList (m eta' : Nat) : List Nat := (List.range 129).filter (gapHas m eta')

/-- `(m, eta) in gaps()`. -/
def keyIn (m eta' : Nat) : Bool := !(gapList m eta').isEmpty

/-- `gaps()[(m, eta)][0]`. -/
def maxGap (m eta' : Nat) : Nat := (gapList m eta').foldl max 0

/-- `minimal()` times `fee`, by size, missing endpoints, gap and column. -/
def agg (m eta' g col : Nat) : Nat :=
  boxSum fun a1 z1 e => if eta a1 z1 = eta' ∧ 7 * e + z1 = col then minimal m g a1 z1 e * fee a1 z1 else 0

/-- `bins(i)[(M, eta)]`: row `low`, column `col`. -/
def bins (i M eta' low col : Nat) : Nat :=
  if i ≤ M ∧ keyIn M eta' = true ∧ low ≤ maxGap M eta' then
    ((List.range 129).map fun g => if i ≤ g then
      ((List.range 129).map fun d => if g - d = low then agg (M - i) eta' g col * erasures i d else 0).sum
    else 0).sum
  else 0

end Uniform2752InteriorBandSieveBinsRef
