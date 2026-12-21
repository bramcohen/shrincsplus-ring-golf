import Uniform2754ChainRepairLedger
import Uniform2754ChainRepairPairInt
import Uniform2754OrderedDateTwelveRows
import Uniform2754OrderedDateTwelveNat
/-!
UNTESTED (not built by the author).

Piece (39): the date-twelve obligation from the chain's ledger predicate.

`Coins.correct n E` (`ChainRepairLedger`) says `forall a b, a + b <= n -> table8 a b <= E a b /\ 0 <= E a b`; it is
what `Visits.terminal` proves for the stored archive table `E` (rounded archive of the terminal recurrence).
The date-twelve obligation of the ordered branch only reads `k + h <= 77`, so:

* `dateTwelveBound_of_correct`: `Coins.correct 77 E` and `DateTwelveBound E` give `DateTwelveBound table8`.

* `dateTwelveBound_of_completeEnd`: the same with the concrete archive of `Coins.Integers.completeEnd`
  (`correct n (cash canonical36)` from `keys : ready`, the decidable check `forall k d, k + d < 18 -> gridOK ..`):
  `keys` and `DateTwelveBound (cash canonical36)` give `DateTwelveBound table8`.

* `dateTwelveBound_table8_of_nat`: the end of the chain, `table8` bounded at date twelve from `keys : ready` and
  natural-number row comparisons for `S = canonical36`, `M = U = 2^128` (`dateTwelveBound_of_nat_rows`);
* `dateTwelveTerm_cash`: for a Nat sheet `S`, the term of `cash S = S / 2^128` is the single fraction
  `S k h * (N)_(k+h) / (2^128 * h! * (k! * 2048^(k+h)))`, the shape a Nat-only row evaluation starts from.

So what remains of the date-12 scalar is `DateTwelveBound E` for the retained archive table `E`, i.e. 78 row
bounds (`OrderedDateTwelveRows.dateTwelveBound_of_rows`) on the stored numbers.

Consumer: the overflow debit of the ordered branch.

No `sorry`.
-/
namespace Uniform2754.OrderedAssign

theorem dateTwelveBound_of_correct {E : ℕ → ℕ → ℚ}
    (m : Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.correct 77 E)
    (hb : DateTwelveBound E) :
    DateTwelveBound Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 :=
  DateTwelveBound.of_cap (fun k h z => (m k h z).1) hb

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Integers

theorem dateTwelveBound_of_completeEnd (keys : Integers.ready)
    (hb : DateTwelveBound (cash canonical36)) :
    DateTwelveBound Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 :=
  dateTwelveBound_of_correct (completeEnd 77 keys) hb

theorem dateTwelveBound_table8_of_nat (keys : Integers.ready) (Rn : ℕ → ℕ) (D : ℕ) (hD : 0 < D)
    (rows : ∀ k, k ≤ 77 → (∑ j ∈ Finset.range (77 + 1 - k),
        canonical36 k j * (77 : ℕ).descFactorial (k + j) * 2048 ^ (77 - (k + j)) *
          ((77 : ℕ).factorial / j.factorial)) * D ≤
      Rn k * (Integers.U * k.factorial * 2048 ^ 77 * (77 : ℕ).factorial))
    (outer : (∑ k ∈ Finset.range 78, Rn k) * 2 ^ 25 ≤ D) :
    DateTwelveBound Short2755.Primary.RootGame.Alias29.Reentry.Partial.table8 :=
  dateTwelveBound_of_completeEnd keys
    (dateTwelveBound_of_nat_rows canonical36 Integers.U (by unfold Integers.U; positivity) Rn D hD rows outer)

theorem dateTwelveTerm_cash (S : Integers.Sheet) (N k h : ℕ) :
    dateTwelveTerm (cash S) N k h =
      (S k h : ℚ) * (N.descFactorial (k + h) : ℚ) /
        ((2 : ℚ) ^ 128 * (h.factorial : ℚ) * ((k.factorial : ℚ) * 2048 ^ (k + h))) := by
  unfold dateTwelveTerm tariffT cash Integers.norm Integers.U
  push_cast
  first
    | ring
    | (field_simp)

#print axioms dateTwelveBound_of_correct
#print axioms dateTwelveTerm_cash
#print axioms dateTwelveBound_table8_of_nat
#print axioms dateTwelveBound_of_completeEnd

end Uniform2754.OrderedAssign
