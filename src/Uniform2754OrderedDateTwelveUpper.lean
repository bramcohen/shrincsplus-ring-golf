import Uniform2754OrderedDateTwelveKeys
/-!
UNTESTED (not built by the author).

Piece (55): the date-twelve scalar from W2's terminal sheets through their `upper40` and `upper36` theorems.

The generators of `generators/rounded` (`terminal.py`) emit the stored sheets `fee40m0 .. fee40m4` (the profile
`fee40 = front fee40m0 .. fee40m4`) and `fee36`, check their eight diagonal intervals each with `decide +kernel`
(modules `Back0..4`, `Next`, `End`), and `Upper` proves `Coins.Rounded.upper40 : Integers.upper40 fee40 77` and
`Coins.Rounded.upper36 : Integers.upper36 fee40 fee36 77`.  So the six interval checks of `OrderedArchiveCorrect` are
already done by the generated modules, and this piece needs only their two conclusions:

* `dateTwelveBound_table8_of_upper`: for ANY profile `Y` and sheet `E` with `Integers.upper40 Y 77` and
  `Integers.upper36 Y E 77` (the exact statements of W2's `Upper`), and one closed comparison `outer` on `E`,
  `DateTwelveBound table8` (the `keys` hypothesis is `Integers.keys`).

The instantiation, in a module generated next to `Upper` (outside `src`), is

    theorem dateTwelve : DateTwelveBound table8 :=
      dateTwelveBound_table8_of_upper fee40 fee36 upper40 upper36 (2^40) (by positivity) (by decide +kernel)

with `outer` the closed comparison on the stored `fee36`.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins

theorem dateTwelveBound_table8_of_upper (Y : Rounded.Profile) (E : Rounded.Sheet)
    (u : Integers.upper40 Y 77) (v : Integers.upper36 Y E 77) (D : ℕ) (hD : 0 < D)
    (outer : (∑ k ∈ Finset.range 78, rowCeil E Integers.U 77 D k) * 2 ^ 25 ≤ D) :
    DateTwelveBound Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 :=
  dateTwelveBound_table8_of_sheet E (Integers.twoBills 77 77 le_rfl Y E Integers.keys u v) D hD outer

#print axioms dateTwelveBound_table8_of_upper

end Uniform2754.OrderedAssign
