# Aligning a common record at 2,752

## Approach

Begin with any [placement](ReaderCompletion2752.md) of the base law
at each pair of halves. Choose a finite record of the pair and its
base draw. Its distribution must agree across pairs. In particular,
a function of the base alone qualifies. The record should determine
usability but leave the required free cells available to vary.

## Estimate

The construction is exact. If a record has $n$ of the $N$ original
indices at one pair, it has the same number at every pair. Each
compatible local index therefore receives weight $(n/N)/n=1/N$
when $n>0$. No local draw is requested when $n=0$.

## Proof

Use the completion product to write every placement as a uniform
index $w$ in the same finite set. Write $r_j(w)$ for the record at
pair $j$. Fix a reference pair $j_0$. Equality of record laws gives
equal counts at each value by testing its indicator. Matching these
finite fibres gives a permutation at pair $j$ sending $r_{j_0}$ to
$r_j$. Only the record has to agree across this permutation.

Take the exterior to be a uniform reference index $i$. At pair $j$
draw $w$ uniformly from the full fibre $r_j(w)=r_{j_0}(i)$. The
permutation supplies one member of this fibre. Averaging over the
exterior is equivalent to averaging over $r_j$ by the permutation.
Group the outer sum by record. For each nonempty group its size
cancels the denominator of the inner average. Empty groups contribute
zero. This proves the original placement law for each pair.

A test of the record now has the same value across all pairs and
local draws at one exterior. In particular a test that factors
usability gives the stability premise. Adding a tape and reindexing
the local completions preserves this pointwise identity. The two
fresh products of [the reader draw](ReaderProductDraw2752.md)
also preserve it by projection.

For arbitrary rows that inspect the key, equality of record laws
requires proof. Averaging over the two halves together does not give
that equality. In the common-record case the identity follows by
applying the same record function to equal base laws.
