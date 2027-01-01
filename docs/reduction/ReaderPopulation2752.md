# R9 — where to sum the residual estimates

At main c36daa3b83 the intended proof needs the population
version. The estimate at a fixed exterior does not follow from
either counting argument. The conditional theorems are valid.
Their premises are satisfiable, for example with empty events.
The problem is using them for the particular R9 witnesses.

## Two different missing averages

Put H=2^128, f=1/H and B=H². [ReaderGrid](../../src/ReaderGrid2752.lean)
takes dω as a function of the usable exterior alone. Thus at
fixed ω the sum over a,s does not resample a single tape word.

* **L.** The right side of hLb is B·6Nf²=6N. Consider a single
  predictable free first read with one specified full-word target
  common to all pairs. Take all rows usable, the exterior to be
  the uniform tape and L to be equality of the first word to the
  target for every pair. At each fixed pair exactly a fraction
  1/B of tapes match. This meets the first contribution of
  [PlayerResidual §5](PlayerResidual2752.md). Yet on a matching
  tape the left side is B, greater than 6N for 1≤N<B/6.
  Even one such test invalidates the inference from freshness
  before drawing the word to the asserted count after fixing it.
* **I.** The missing average is over the **deleted tuple** in
  [Launch witness §5](ReaderLaunchWitness2752.md), not merely
  over the service tape. For a finite countermodel take a single
  place, an exterior containing one uniform H-valued coordinate
  v, and all pairs usable. Take Bad empty, BaseGood and Pp true,
  Kc=1 and Ip=I the event v=0 for every pair. Split off v,
  retaining the pair and any other coordinates in Base. The
  fraction 1/H meets the projection estimate 119808f. At v=0
  the normalized hIb instead requires 1≤2^−1500+119808f,
  which is false. Even hKb can hold here with star=119808
  and M=0. Fixing the source exterior and varying a,s is not
  the equal-multiplicity decomposition of the destination by
  its projection and deleted tuple.

These examples refute the two changes of quantifier. They do
not assert that a particular installed run realizes either
example. A direct pointwise proof would need additional
information controlling the pair counts on every exterior.

## All Lean consumers on this revision

The following is the complete chain from a search of the tracked
Lean sources for hIb, hLb and the names of the consuming results.
All four are in Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.

| Declaration | Role |
|---|---|
| [ReaderSupply2752.residual_blocks](../../src/ReaderSupply2752.lean#L232-L264) | Takes the two pointwise premises and immediately sums them. |
| [ReaderPath2752.installedPath2752](../../src/ReaderPath2752.lean#L125-L163) | Passes both to residual_blocks at line 163. |
| [ReaderGrid2752.installedPath2752_gates](../../src/ReaderGrid2752.lean#L197-L211) | Passes both to installedPath2752 using coupled_grid. |
| [ReaderGridP2752.installedPath2752_place](../../src/ReaderGridP2752.lean#L128-L142) | Independently passes both to installedPath2752 using coupled_gridP. |

There is no further Lean caller of either wrapper. Mentions in
ReaderGateDisj2752 and ReaderLiveFees2752 are comments. In
particular changing only the gates wrapper leaves the placement
route unchanged.

## Population repair

Use [ReaderResidual2752 at 23348c9ae1](https://github.com/bramcohen/shrincsplus-ring-golf/blob/23348c9ae1fc23d5ff9e69b8ad77fd59474eafd0/src/ReaderResidual2752.lean).
Write C=card Ω₀ and sum over the entire population, with false
events off usability. Supply

    ∑ω,a,s ind I ≤ CB / 2^1500 + 119808 f ∑ω,a,s Kc
    ∑ω,a,s ind L ≤ CB · 6Nf².

Use hI_of_vp_fibers on the destination population with a
separate splitP for each place, and hL_of_tapes on the
pre-exchange product with Tp N, redoing the exchange for
each tape. The marker injection is deterministic at each ω.
Keep hKb as written and sum it in residual_pop. No change
to ε, the budget or the path conclusion is needed.

That donor defines residual_pop and installedPath2752_gates_pop.
Its header mentions installedPath2752_pop but there is no
separate declaration of that name there. For main, factor
installedPath2752 at line 163 by taking the two summed premises
and calling residual_pop. Reuse the two existing wrapper proofs
with that factored theorem. The placement wrapper needs its
own population version because its gate type is ReaderGateP.
The old interfaces can remain corollaries by summing over ω.
