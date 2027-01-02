# R.13.6.2.u7 and u9 — exact upper edit quota

[Reader count criteria](ReaderSeededQuotas2752.md)

## Approach

Replace the edit functions of WinnerEdits with an exact cardinality
test for each observed request. Keep the fact that the old answer
depends on the winning row alone.

## Estimate

Estimated scope is one finite counting module and one installed
specialization. The following exact parameters are measured from
ReaderUpperEditCount2752 and ReaderInstalledUpperEdits2752. There is
one old answer per winning row. The upper S case allows one accepted
answer and the upper I case uses the cardinality of the interior
word test. The argument uses no approximation of either alphabet.

## Worked argument

Write S for the finite offered rows and H for the winning rows in S.
Let A be the nonempty finite replacement alphabet and P the accepted
subset. The exact quota is

    |H| ≤ |P| floor(|S| / |A|).

Partition H by old answer a in P. At fixed a the pair of a winning
row and a replacement must map injectively into S, since the recovery
function can reconstruct both arguments from the moved row and a.
Thus each fiber has cardinality at most floor(|S| / |A|). Sum over P.

Conversely let n be this floor. Embed H into P × Fin n, and embed
Fin n × A into S. A winner is assigned its first coordinate as the
old answer. Combine its second coordinate with the replacement to
give a moved row using the second embedding. Together the moved row
and old answer determine the winner and replacement by injectivity of
both embeddings. Extend this inverse by the identity off the image.
Define the old answer outside H arbitrarily and the move there to
return its argument. Neither construction requires that H or S be
nonempty. Empty P or zero quota forces H empty.

Substitute the equivalence into each alternative in UpperEdits.
For a singleton the quota is independent of its chosen field element.
The actual fiber bounds and classification remain gaps. The result
does not assume a distribution on offered rows.
