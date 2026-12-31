# From rational endpoint prices to sieveRate (6.2.2.13)

Let v0 :: xs be the upper row of the menu at the entering rate.
Write H0 for the no-endpoint amount and H i for the age amounts
in numerator units, so their physical values are divided by 2^224.
Assume H0 ≤ v0 and H i ≤ xs.getD i 0 for i below six, with H i
zero past the row. For any integer-valued weight f put

    pay xs H f = sum over (a,i) in xs.zipIdx of H i * f i.

The charge in numerator units at code zero is 128*H0 plus pay
with f i = 2^(5−i). At code j+1 below seven it is pay with
f i = 2^(6−j) if j ≤ i, zero otherwise. At code j+7 below
thirteen it is H j * 2^(5−j). Use zero beyond thirteen. Divide
these numbers by 2^231, since each age has 128 equally weighted
endpoint choices.

Each charge is at most the corresponding sieveRate. For pay,
induct over the indexed list, comparing H i to the first projection
of its entry. The index bound follows by zipIdx membership.
Map the resulting natural sum through the cast by the same
induction. In the release case distribute the test to get exactly
released. The other two branches are unchanged and compulsory.
Use exact_mix and mix_shape on v0 :: xs for all thirteen entries.
No condition on support is inferred from this comparison. Supply
true support separately to liveMix.
