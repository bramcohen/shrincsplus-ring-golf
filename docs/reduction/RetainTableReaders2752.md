# Replacing all three terminal table functions

Use [the complete packed readers](RetainDemand2752.md) for front
and rear and [the projected last rank](RetainLastProjection2752.md)
for the last alphabet. Leave the common forward sweep and its
comparison integer unchanged.

## Estimate

At load q use D=q on the large branch and D=min(q,12) on the
small branch. Share the word for all degrees n up to D. To handle
queries outside this usage set the actual degree to max(D,n).
The [index check](scripts/RetainTableReaders2752.py) counts 39
load and degree pairs across q=6 through 28. It covers 138,897
degree and component tuples across the three reads and 35,834
rank triples counting a triple once per containing load. These
counts concern the ordinary degree box. The proof below needs
no assumptions on where a calling function reads.

## Substitution

Allow plan hints to be arbitrary functions of the slot and
context. For a front query at degree n and column i use the
packed group read if q≤28, n≤31 and i≤n. Then n≤max(D,n)≤31.
The front read equality applies at this degree for any mask,
group, count parameter and first slot. Keep the same cap word.
For a rear query impose in addition that the mask is below
sixteen, the isolated limit is at most q and the first component
is at most n. At group zero the two-wide equality applies, and
at positive group the four-wide equality applies. In particular
the rear table takes its first component **before** its degree,
whereas the row functions take the degree first. For a rank
query use the checked projection with exactly the same mask,
price unit, counts and coefficient index. Its own guard enforces
the exponent restrictions. Retain the original value on every
failed guard.

These three function equalities give equality of the table
records by extensionality in their arguments. Substitution into
the common score proves equality before the final integer
comparison. Thus the same target suffices for the width and the
same structural bound suffices for the joined sum. Neither a
coverage assumption nor an error allowance for the replacement
is needed. The remaining width comparisons are numerical.

## Cost

Use a symbolic record equality, one case split per guard and
the existing read theorems. No normalization of a plan, mask
table, common score, or width target is part of this proof.
Isolate the record identity from the final score transport to
keep the dependency on the forward sweep local.
