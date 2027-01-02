# One target with multiplicity (6.2.2.13)

Let T : Nat → List Atom supply a single token at each start
(0 entering, j+1 arriving on j). Let w count identical target
words. For a fixed M, let alternatives M T concatenate T(j+1)
for the supported j below four. Form block M T w c m by crossing
the singleton [(15,0,w)] with forced M copies of T(M.force), c
copies of T 0 and m copies of alternatives, in that order.

For i below sixteen assume the profile v has multiplicity w
and at all relevant starts r its factor K M v r equals
evalAt (2^stride K M) i (T r). Then

    evalAt (2^stride K M) i (block M T w c m)
      = seed K M v * factor K M v 0 ^ c * arrival K M v ^ m.

Apply crossEval and copiesEval three times. The singleton evaluates
to w. If M.force = 0 the power is zero, otherwise one. Evaluating
the concatenation adds evaluations, so induction over the four
dates with arbitrary accumulator gives the same fold as arrival.

If each relevant start has weight ≤ 16*M.n, then

    weight (block M T w c m)
      ≤ w * (16*M.n)^(c+m+forced M) * 4^m.

The corresponding induction bounds the concatenation by four
times the per-token bound, including the empty case. Apply the
weight product and power laws, monotonicity and the power laws
for products and sums. Thus each target's multiplicity is charged
once, regardless of the number of tokens. Summing over targets
with total multiplicity M.n yields the volume bound. There is no
generation of the conceptual product list during table evaluation.
