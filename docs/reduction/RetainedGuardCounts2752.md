# The 65 terminal counts

## Approach

For c inner helpers and h outer helpers, count labelled assignments
that supply all four terminal requirements. The same target column
is used throughout. Use the signed mask formula in
`Alias29ContactsSigned.lean` to evaluate this count before applying
the terminal price. Only 0 ≤ c ≤ 12 and 0 ≤ h ≤ 4 are needed.

## Estimate

There are 255 guard ranks with multiplicity and four choices of
direction, hence 1,020 columns. The outer alphabet also chooses
one of six offsets, giving 6,120 possibilities per helper.
The largest unfiltered count is 1020^13 times 6120^4. The signed
formula instead sums over 165 possible rank keys, with zero
multiplicities allowed, and the sixteen masks of requirements.
A separate check of each group of five counts keeps the individual
kernel reductions small.

## Proof

Fix a target and a mask of requirements that no helper is to supply.
The indicator of satisfying the four requirements is the signed sum
over masks of the product of these individual avoidance indicators,
by `Contacts.Masks.signedExpansion`. The product splits into inner
and outer factors. Sum independently over the labelled choices in
each factor, which gives the cth and hth powers of two counts.

The inner count is `FastPairs.centerAt` at zero by `fourCount`.
For the outer count sum the same function at the six offsets
512, 513, 1024, 1025, 1536 and 1537. These are exactly the sites
used by `PhysicalRanks.shifts`, in a different order. By `sumSides`
the result is `FastPairs.offAt`. The signed sum over masks and then
the sum over targets now give `FastPairs.evaluate (FastPairs.mono c h) 165`
by `signedCount`. This is an integer identity with the natural
number `UnionLaw.guardCounts c h` cast to the integers. It does not
divide by the number of assignments.

Run the independent check from the repository root.

```sh
python3 -I -B docs/reduction/scripts/RetainedGuardCounts2752.py
```

The check compares the signed expansion with the union recurrence
for every count. Use `--lean` to emit the integer table and its
kernel checks.

## Integer terminal prices

For c ≤ 12 take D = 1020^(c+5) · 24 · 2048^4. Multiply the h-th
summand of the uncapped guard price by D. Its numerator becomes

    cached(c,h) · r^h · (1020 · 2048)^(4-h) · (24 div h!).

Each h! divides 24 since 0 ≤ h ≤ 4. Add the five numerators and
take the minimum with D to obtain N. Then 0 ≤ N ≤ D and D > 0.
The terminal lower integer is (N · 2^200) div D and the upper
integer is (N · 2^200 + D − 1) div D. The remainders are strictly
less than D, so both enclose the capped price after division by
2^200. Both integers are at most 2^200, including the saturated
case N = D.
