# Select the small-marker menu from the entering front

A refinement of [InteriorCaseMenu](InteriorCaseMenu2752.md).
A case fixes the branch, exit cap and first date j. Even inside
one case [mixAt](../../src/Uniform2752InteriorBandFirstTerms.lean)
uses different rates as the physical center count n and incoming
flag f vary. Thus the per-case condition alone would still need
a simultaneous quote. For example Front (9,5), cap 1 gives
rates 9 and 7 at counts zero and two. This illustrates the
dependence without asserting those inputs occur together.

## Select before summing descriptions

Let F=j/4 and let P be the upper exit cap at this block, including
the extra two at width 16 in block zero. For each fixed case c
and draw a,r read n and f from the base description of fromTickets
with arbitrary default menu zero. Use the center count at boundary
F and History.flag at F. Let (E,L) be prices.front[f] from the
matrix input for c. Set

    R = max (E ∸ n) (L ∸ (n ∸ P)).

On nontriples let v be the first tuned endpoint ≥R from
[the grid](scripts/Uniform2752InteriorGrid.py). The physical
rate is bounded by R because the entering deduction is n at
early first markers and n∸P at late ones, before the rank
deduction. This uses the two site maxima from InteriorHistory
§5. The required check R≤2q+4 is the same range check as
successful upper lookup in mixAt on the complete integer list.
Use the uncompressed n before taking the maximum over the
compressed final row. On triples take v=0 since firstMass
uses orderMass on the empty set. Off support use zero as fallback.

The exact source constructor at 5efba78c4 is

```lean
def varyingSource (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (v : Bucket q → Ticket → ℕ) : Source k q where
  size := hi
  get a r := onTape k a r (placement k a r) (menuAt q (v a r))
  facts a r e _ := tapeFacts lo hi (completeAtLoad q) e
    (placement k a r) (menuAt q (v a r))
```

Use opens as in Uniform2752InteriorParamMenu. The reduced checks
premise for caseTicketJoint becomes

```lean
∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
  ∀ c ∈ cases selected k q, ∃ v : Bucket q → Ticket → ℕ,
    Nonempty (SourceCheck (varyingSource k q lo hi v) c f)
```

Here f in the Lean statement is the common kernel. At a fixed
draw the source has the same DrawData as fromTickets at the
single number v a r. The menu-independent base key proof works
without change. Likewise positive mass on a draw implies positive
mass for that constant-menu source at this draw, so actualLabels
and menuExact can be applied pointwise.

For every positive description, fill preserves the entire mask
list, date and block center counts. History.flag at F is a
recursion only on the date and the masks before F. These fields
agree with the default-menu base. The chosen endpoint is thus
constant on the positive part of a trace fibre, even after
forgetting the particular a,r. The first marker choice cannot
change the rate used to price it.

## Paying the rounded endpoint

Keep the lists chosen by menuAt q v for each large set.
By menuExact they are legal for the physical draw. Restrict
to supported lists as in BandProofRecheck2752 at c670cf485.
For marker rank i, the local residual bound is at most
max(R−i,0) by the two deductions. At the same fixed list
this is at most v∸i. Multiply over positions. Empty products
give one. The gap weights, list denominators and membership
tests have not changed. Hence the endpoint falling product
bounds the physical one termwise. Now restore any omitted
nonnegative terms at the endpoint. The tuned row for R is
a coordinatewise maximum including the endpoint's array
by construction. No monotonicity of the optimized sieve
across stopping choices is needed. wmix is positive at each
of the thirteen output coordinates, in the sense of preserving
pointwise inequalities, since it uses sums and unsigned powers
of two. Finally vmax in firstTerms dominates the row at the
actual n whenever n is compressed. All bounds apply before
the single share allowance and add zero ticks to it.

This removes the common-rate hypothesis at the level where it
actually varies. The physical site maxima, list payment and the
integer checks of the sampled rows are separate premises. Allow
about 6–12 kB for the variable source and the projection onto
the entering state.
