# Retained front: the sieve certificate interface (2,752)

Interface note for the front bound of
[RetainedContact2752 §6](RetainedContact2752.md), eq (5). It fixes the
definition of `frontNumerator`, its relation to
`Uniform2752InteriorBandSieveUpperRef.upperRef`, and the statement of the
612-case theorem. Both sides (the consumer of the bound in §6 and the
certificate) use this convention. No proof is given here.

## Convention

All values are integer numerators on the `2^-224` grid
(`Uniform2752InteriorBandSieveUpperRef.SCALE = 2^224`): a stored front
entry `x` stands for `H[d] = x / 2^224`, as in §6.

The stored fronts come from `docs/reduction/scripts/RetainedTariff2752.py`,
`cases()`:

    front = early.sieve.upper(29, r, max(0, first-j-1), triple)

with `first = 6` (asserted in the script), so the first index is
`max(0, 5 - j)`, which is the natural-number subtraction `5 - j` in Lean.
`r` is the rate of `early.prices.dated(32, 29, end, j, triple)`, which is
`Recorded.firstRate e j b` (worker 11: the exact `ceil(max P / 32)` over
the window `j+1 .. j + (if b then 2 else 9)`). The flag `triple` is `b`.
A triple front has three entries; the script pads to seven with zeros,
and so does `getD d 0`.

## Lean text

```lean
import Uniform2752InteriorBandSieveUpperRef
import Uniform2752LargeFirstBook29
import Uniform2752RetainedDated
import Uniform2752RetainedConcrete
import Uniform2752MarkedExits
import Uniform2752LargeFirstTotals

namespace Uniform2752RetainedFrontSieve
open Uniform2752InteriorBandSieveUpperRef
open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.LargePort

/-- `known(29)` of the sieve: the Q29 book caps. -/
abbrev K29 : Nat → Nat := Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small.FirstBooks.Q29.K

/-- Entry `d` of `upper(29, r, max(0, 5 - j), b)`, on the `2^-224` grid. -/
def frontNumerator (r j : Nat) (b : Bool) (d : Nat) : Nat :=
  (upperRef 29 r (5 - j) b K29).getD d 0

/-- The 612 cases. -/
theorem front_le (e j : Nat) (b : Bool)
    (he : e ∈ MiddleBand.endpoints false (FirstCover.fourth 1 29)) (hj : j < 36)
    (hb : FirstCover.supported 1 j b) (d : Fin 7) :
    frontNumerator (Retained.Recorded.firstRate e j b) j b d.val ≤
      (Retained.Recorded.price e j b).front d := sorry

end Uniform2752RetainedFrontSieve
```

`(Retained.Recorded.price e j b).front d` is `Raw.front (rates e j b) d`,
the field `read fronts 225 d` (by `Raw.tariff`, `front := front`).

## Unfolding, for the consumer

* `b = true`: `upperRef` is the closed form
  `x = ceildiv (r (r-1) (r-2) SCALE) (B^3)`, entries `[0, if first = 0 then x else 0, x (2 - first)]`.
  No sieve evaluation is involved. Only `j ≥ 4` is supported, so `first ≤ 1`.
* `b = false`: `upperRef 29 r first false K29 = (sieveRef 29 r K29).getD (min first 2) []`.
  By definition `(sieveRef 29 r K).getD f [] |>.getD z 0` is the maximum over `h ≤ CUT = 7` of
  `Σ_{f' < 3, f ≤ f'} HRef 29 r (capsOf 29 K) h (7 f' + z)`, and
  `HRef = mainH + Σ_{i ≤ MAXM} ceildiv (extraRef …) (FAR · NEAR · T^i)`.
  A consumer bound of the form `bill ≤ HRef 29 r (capsOf 29 K29) h col / SCALE` for each `h`, summed over
  `f' ≥ first` at `col = 7 f' + d`, is therefore at most `frontNumerator r j false d / SCALE`.

## Certificate plan

The 612 cases are equalities in the Python. The certificate proves the
bound `≤`. The 288 cases with `b = true` are closed-form arithmetic. The 324
cases with `b = false` use 20 distinct values of `r` in 30..66, each evaluated once:

* the main part by a walk over the literal `bins(i)` rows of
  `Uniform2752InteriorBandSieveBinsLookup` with a literal gap table equal to
  `gapList` (one theorem per `i`, measured 76 s of kernel and 2.9 GB peak at `r = 30`);
* the extra part through `extra0_le … extra20_le` of
  `Uniform2752InteriorBandSieveBoundAll`, and `extra_le` with `ChOf c = []`
  for `c ∈ {8, 15, 16}`.
