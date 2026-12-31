# W19.77 Preserve all 99 exact column targets with short denominators

At cae8a714ff in Uniform2752ColumnsTargets the 33 chosen cells have
three rational targets each. The 99 denominators take the form

    2^a · 5^b · 41^c,   a < 512, b < 32, c < 2.

The pilot divides each positive denominator by two while even, then
by five while divisible. The residual is one in 71 cases and 41 in
28 cases. There is no assumption that all three targets in one cell
have a common denominator.

For each fraction store its decimal numerator unchanged and the
integer t = a + 512b + 16384c. The three fields occupy disjoint bit
ranges. Taking the remainder modulo 512 recovers a, dividing by 512
and taking the remainder modulo 32 recovers b, and dividing by
16384 recovers c. Their powers reconstruct the exact denominator
before any rational normalization.

Emit the original match arms for k = 0 and i from 8 through 26,
then k = 1 and i from 11 through 24, consuming three pairs per cell
in the existing mean, H₂, fee order. These are precisely the
intervals in chosenB. Keep the default zero triple, chosen_iff and
all arithmetic checks. Generate ordinary rational syntax with the
two original literal arguments of each division at elaboration time.
This keeps the types used by the exact checks in W19.11 unchanged.

Run python3 -I -B docs/reduction/scripts/ReaderTargetForms2752.py.
The 17862 B of match arms are reproduced byte for byte, with SHA256
554cb72dea58de54dcae47f9b08da7269ea3faa79e9dd4842fdb4d1f91bdeed0.
The list of decimal pairs takes 7821 B. Reserve 4041 B for syntax,
generation, imports and minification overlap. Model −6000 B and
+1 CPU s of elaboration at about 10 ms per fraction, 0 μG. This
counts only the target expressions, outside the comparison proofs
in Uniform2752ColumnsTBoundsCells. Check final bytes, generation,
peak memory, comparator replay and printed axioms before adoption.
