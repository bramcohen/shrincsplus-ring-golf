import Uniform2753SidesCore

/-! Data for the two sides of `SidePair g`.

The tile of `Forest.sides` ending at `r ∈ [1,2047]` has unit `u = 2^v₂(r)`, level `10 − v₂(r)`,
position `r / 2u` and left end `r − 2u`. Its weight `wholeTile g (1/134)` equals `wNum g r / wDen g r`.
`wn` rounds that weight up to a numerator over `2^M`. The left side uses gap `g−1`, the right
side gap `g`, and both use the same tiles by reflection. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides
open Finset

def low : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, r => if r % 2 = 1 then 0 else low f (r / 2) + 1

def unit (r : ℕ) : ℕ := 2 ^ low 11 r
def level (r : ℕ) : ℕ := 10 - low 11 r
def pos (r : ℕ) : ℕ := r / (2 * unit r)
def lft (r : ℕ) : ℕ := r - 2 * unit r
def dist (x : ℕ) : ℕ := min x (1024 - x)

/-- Rate numerator over `2u`. -/
def rateNum (g r : ℕ) : ℕ := 2 * unit r + 4 * min (2 * unit r) (3 * g + 2)
/-- Edge numerator over `u`. -/
def edgeNum (r : ℕ) : ℕ := if level r < 10 ∧ pos r = 0 then max (unit r) 48 else unit r
/-- Alias fee denominator, zero when there is no alias fee. -/
def aliasDiv (r : ℕ) : ℕ :=
  if level r = 10 ∧ dist (pos r) < 512 then max 24 (2 ^ (1 + Nat.log2 (2 * dist (pos r) + 1))) else 0

def wNum (g r : ℕ) : ℕ :=
  if aliasDiv r = 0 then rateNum g r * edgeNum r
  else rateNum g r * (134 * unit r + aliasDiv r * edgeNum r)
def wDen (_g r : ℕ) : ℕ :=
  if aliasDiv r = 0 then 2 * unit r * (134 * unit r) else 2 * unit r * (134 * unit r) * aliasDiv r

/-- Weight rounded up to a numerator over `2^M`. -/
def wn (g r : ℕ) : ℕ := (wNum g r * 2^M + (wDen g r - 1)) / wDen g r

def spec (g gap : ℕ) : Spec := ⟨gap, wn g, lft⟩
/-- The price numerator over `2^(2K)` for left rows `L` and right rows `R`. -/
def costNat (g : ℕ) (L R : Trie) : ℕ :=
  (List.range (2049 - g)).foldl (fun s y =>
    s + (spec g (g-1)).val L y y * (spec g g).val R (2048 - g - y) (2048 - g - y)) 0

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.SheetMass.Sides
