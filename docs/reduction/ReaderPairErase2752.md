# Isolating the MorePairs diagnostic table

At cae8a714ff, MorePairs has 116213 bytes in S. Drop lines
9–590, 625–629 and 668 inclusive from the submission copy.
Keep the original diagnostic check in development. The remaining
4042 bytes have SHA256
5390eb4e248db57a795eac9b9546284c3c3c736ef27a87e552453cf7fe952195.
The change removes the local ProductRow, count, rows, checked
and its axiom print. No change to either import or options.

## Independence argument

The certificate checked is the conjunction of the shape,
index and weighted total equalities. The only use of rows
outside its own definition is this certificate. The command
printing its axioms is its only explicit use. In particular the
actual rates definition zips indices with the literal totals.
Neither declaration uses rows or checked. The charge uses rates,
then fits uses charge and the original tightTable. Its proof by
cases and decision remains intact. Left, bridge and
fromIsolatedAndPairs retain exactly their old types and proofs,
including all hypotheses of the conditional result. There is
no replacement by a new hypothesis asserting the totals.

To see why the distinction matters, changing a digit of rows
could break checked but leaves rates definitionally identical.
Changing a digit of totals would change the decision in fits
or its input and is outside this cut. For an independent check
of the development table take Python ast.literal_eval on the
right sides of rows and totals. I verified the 31 indices in
order, the 575 quadruples partitioned into lists of length n−1
for second index n, and the following list equality.

    [sum(comb(n,j+1)*sum(x) for j,x in enumerate(a))
      for _,n,a in rows] == totals

This check is for reproducibility only. No digest or external
calculation enters the Lean proof.

## Reach and price

A scan of the 8399 S blobs selected as in ReaderShortNames2752
and independent git grep of src at cae8a714ff, 315d20a4c and
6263f64d0 find only Flex importing MorePairs and Flex,
CombinedPaths, Partial and Plan mentioning MorePairs.charge
outside the module. Of the 5615 modules in the inclusive reverse
closure of MorePairs on the redirected graph, 73 are missing
in that length-matched sample. Check the final source again,
including implicit tactic uses, then queue the downstream replay.
If checked is a required independent deliverable, retain it
and give no credit. This proposal concerns the two-root S copy.

| Scope | Direction | Δ μG | Δ CPU s | Δ B | Risk |
|---|---|---:|---:|---:|---|
| S MorePairs | buy space | 0 | 0 | −108000 | medium |

The gross cut is 112171 B. Reserve 4171 B for spacing, comments,
axiom print and internal names. The removed text contains 2345
ASCII spaces. Exclude the deleted declarations from any later
dead-code pass. Keep the module launch in full. No replay timing
is available for the removed kernel decision. The allowance
alone can fund all 90000 B in ReaderFrontRates2752 with 18000 B
left if both designs survive review.
