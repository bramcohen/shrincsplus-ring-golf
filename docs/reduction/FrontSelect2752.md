# Selection by shared monomial indices

Work on the SelectionCheck interface at 2a54a2d0d in
LargePort.Retained.Recorded.SelCheck. The empty prescription still
pays both dated spots. A nonempty prescription with no terms costs
zero. All other columns evaluate at the same eight Y coordinates
for this row. Across different prescriptions the **same exponent**
can have different coefficients. Cache just its monomial.

## Checked interface

```lean
abbrev Exponents := List ℕ
abbrev Entries := List (ℕ × Exponents)
abbrev Indexed := List (ℕ × ℕ)
abbrev RawTab := List (List ℕ × Entries)
abbrev IndexTab := List (List ℕ × Indexed)

def decodeCol (D : Array Exponents) (L : Indexed) : Entries :=
  L.map fun p => (p.1,D[p.2]?.getD [])
def decodeTab (D : Array Exponents) (T : IndexTab) : RawTab :=
  T.map fun p => (p.1,decodeCol D p.2)
def indexCol (V : Array ℕ) (L : Indexed) :=
  (L.map fun p => p.1 * V[p.2]?.getD 1).sum

theorem index_eq (Y : Fin 8 → ℕ) (D : Array Exponents) (L : Indexed) :
    indexCol (D.map (mono Y)) L = colN Y (decodeCol D L)

def shortTab (V : Array ℕ) (T : IndexTab) (e j : ℕ) (b : Bool) (s : ℕ) :=
  decide (dated e j b s * 2^97 ≤ (price e j b).price s * donor e j b s 0) &&
  decide (dated e j b (s+1) * 2^97 ≤ (price e j b).price s * donor e j b s 1) &&
  T.all fun p =>
    if p.1.sum = 0 then
      decide ((dated e j b s + dated e j b (s+1)) * 2^128 + indexCol V p.2 ≤
        (price e j b).price s * 2^56)
    else p.2.isEmpty ||
      decide (indexCol V p.2 * 2^(88 + 25 * p.1.sum) ≤
        (price e j b).price s * marks e j b s p.1 * 2^144)

theorem short_eq (D : Array Exponents) (T : IndexTab) (e j : ℕ) (b : Bool) (s : ℕ) :
    shortTab (D.map (mono (askY e j b s))) T e j b s =
      rowTab (decodeTab D T) e j b s
```

For index_eq use map_map and List.map_congr_left. Array.getElem?_map
reduces an index lookup to Option.map. Split on the original lookup.
A hit is reflexivity and a miss uses mono Y [] = 1 by prod8 and zero
exponents. Thus no bounds premise is needed. For short_eq use
List.all_map and function extensionality at the predicate. Apply
index_eq, split on sum zero and then on the entry list. In the empty
positive-degree case the old test is 0 ≤ RHS. In particular moving
isEmpty before the sum test would be wrong. Two positive spots and
a zero fee distinguish the inner predicate only. For a full arithmetic
example take both dated numerators equal to 1, fee numerator 2^72,
both donors 2^25 and one zero-degree row with an empty column.
The two direct tests hold at equality, 2^97 = 2^72 · 2^25. The sum
test fails since 2^129 > 2^128. This example varies the inputs freely
and makes no assertion about occurrence in the supplied tables. Certify decodeTab D T = table terms once per
coverage value. Rewrite by this equality and apply selection_of with
the original small proof. Use the same checked dispatch tabOf_spec
and coverage_eq. This changes none of the scales or bills.

## Numerical check

Run [FrontSelect2752.py](scripts/FrontSelect2752.py) with the src
directory of e9265d769a2d8e403864204539ab85bf2c54eaa2, which contains
the eleven original literal selection tables. Read each named table
as numeral lists. Check that all 495 length-eight prescriptions of
degree at most four occur exactly once by distinctness and the
stars-and-bars count. Evaluate the original integer inequalities after
skipping only the vacuous marked rows. A repeated-slot list represents
each monomial, so evaluating the support uses ordinary multiplication.

All 10,134 supported (endpoint, date, flag, later date) rows passed,
including both direct tests. There were 9,527 distinct (coverage,Y)
pairs. Of 5,016,330 prescription checks, 4,169,448 remain after
dropping zero marked rows. Within one column there were no duplicate
exponents. Sharing across columns changes 37,840,010 monomial calls
to 3,878,344 over distinct (coverage,Y) pairs. This counts possible
reuse. Kernel sharing and speed remain unmeasured. SHA-256 of the
four summary lines is
`c7da9caccfc80bdd1d957f07bdf47d1d73d97e579fd0561cfeb4bf4210ae6f93`.
The procedure relies on the supplied polynomial tables, whose
derivation must still be checked by Lean.
