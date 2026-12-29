# Constructing the two branch counts at 2,752

## Approach

Start with a finite placement of the original base at each key. Each
point names a leaf. The leaf must determine the exterior of the point,
including the key. This condition is pointwise and can always be met
by retaining the point as part of the leaf. The chosen decoder and the
eligibility test must already be fixed before adding the fresh draws.

Use the original frequencies for the leaves and two independent products
of replica indices for the additional draws. This supplies the exterior
law and both counts in [the residual calculation](ReaderResidualRows2752.md).

## Estimate

The expected loss is zero. Extending every completion by the same finite
product preserves its normalized weight. Different coordinates may have
different sizes. The product is a mathematical index type and requires
no enumeration in the proof. The [finite check](scripts/reader_product_draw_2752.py)
uses local populations of sizes two and three, repeated selector values,
an absent leaf and a zero-weight selector. It verifies 360 completions
using rational arithmetic.

## Proof

For outer state $i$, key $j$ and local completion $c$, let $z(i,j,c)$
be the leaf. Define $p_z$ as the successive uniform means over $j,i,c$
of the indicator for that leaf. The order matters when local sizes vary.
For any projection, its mass at a value is the sum of $p_z$ over the
corresponding fibre. In particular, discarding the fresh coordinates of
the original table and retaining the key, raw table, coins and residual
coordinates gives the exterior distribution by the table bijection.

For each leaf $z$, choose a finite replica of its selector law $S_z$.
Extend each local completion by the product of all these index sets.
At leaf $z$ read only coordinate $z$. Splitting off that coordinate
shows that any event requiring leaf $z$ and a selector in $A$ has mass
$p_z S_z(A)$. All other coordinates average to one.

A live tag $(z,a)$ requires eligibility and positive mass $p_z S_z(a)$.
Route all remaining cases to the idle copy of $z$. At an ineligible
leaf the idle mass is $p_z$. At an eligible leaf it is zero, since either
$p_z=0$ or every selector routed there has mass zero. No division by
a leaf weight is needed.

Repeat the product construction over live tags and idle leaves. Read
the pair of starts and decoded options on the live side, or starts and
unconditioned rows on the idle side. The second split multiplies each
branch mass by exactly its conditional pair probability. Projection
through both products recovers the original leaf pointwise and preserves
the base placement. The residual calculation therefore gives the
installed marginal before the exchange. Matching the later rearrangement
and checking agreement of the reader remain separate obligations.
