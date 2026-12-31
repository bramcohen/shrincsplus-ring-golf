# Second audit of nine low-bill rows

I checked LowBillCensus at 06c5aa641 against the pinned declarations.
This agrees with b8b74ed69 on the interfaces. My suggested staging
counts a composition with explicit child debts as a paper implication.
It keeps actual production separate wherever the row requests that.

## Seven paper deductions

At 275c88ebb, in the namespace and opens of SourceFinalCheck, use

    ∀ t : Fin 28, finalWidths t = true ↔
      ∀ i : Fin 3, singleWalk t i ≤ firstLimit t i

Fix t. Inside the common three-limit check rewrite the fourth argument
using finalUnion_eq, scanUnion_eq, selectedUnion_eq, adaptiveUnion_eq,
LaneFold.laneUnion_eq, Content.shiftUnion_eq. The intermediate widths
are scan, selected, adaptive, central and shift. The zeroPeak to adaptive
and fused to shift row changes only affect the direct calculation.
The last unionScore is separateWalk by definition at these same cuts,
tables, protected weights and setup. Apply checkWidths_iff. This proof
uses pointwise equalities because lists [false,true] and [true,false]
have equal conjunctions but opposite first entries. Applying the forward
direction to finalWalkProbe at t=5 gives 6.1.3.2.1–3 at i=0,1,2.
The pilot is an input here. I did not validate its computation.

For 6.1.4.1 use the reverse direction. The exact independent inputs are

    ∀ t : Fin 28, 3 ≤ t.val+1 →
      zeroNat t * 2^512 ≤ directLimit t * directDen t
    ∀ t : Fin 28, 6 ≤ t.val+1 →
      ∀ i : Fin 3, singleWalk t i ≤ firstLimit t i

Apply List.all_eq_true, introduce t and discard membership. Split each
guard. A disabled guard gives true. For enabled guards use decide_eq_true
of the first input and the reverse direction above on the second. Join
by Bool.and_eq_true. This also proves necessity using finRange membership
and projecting the two conjuncts. Require the independent direct arithmetic
reviewed at 0e64869bb, since using 6.1.2 via final_sound here is circular.
There are 26 direct tests and 69 scalar width inequalities. If only the
two probes are available, leave positive evaluation as a separate debt.

For 6.1 apply final_sound to that result, then retain_of_numerators
to both projections, as in retain_final. At 9b5586cc3 row 6 applies
images2752_low_bill_of_bands with this rational 1136 + 123/1000 ceiling,
6.2 on exactly 2^20 * totalCost exactRows and 6.3 on lateSum. Division
by positive 2^20 gives the 2530580843/2^20 input to hM1_of_balance.
The conclusion uses 5713/4002 and ceiling 10375.

For 6.2.2.5.4.1.4.6.4 work termwise at 5efba78c4. Discard zero mass
terms before constructing the map. On each remaining term take the set
from Source.paidOrder. The false branch of orderMass contradicts its
nonvanishing. In the true branch rewrite the cardinality to guardPerm
length h. Thus for every rational g

    orderMass E x.guardPerm * (g/2048)^h =
      g^h / ((h.factorial : ℚ) * 2048^h).

This follows by div_pow, div_mul_div_comm and one_mul, including h=0.
Use the very same tuple in Source.labels. It supplies injectivity of
the concatenated center list and ordered guards, including disjointness
across the two summands. Apply projectedCost with this map, h<5 and
the offsets in tuple order, commuting the resulting coefficient next
to the double average and keeping 2^200. This pays the factor once
even at repeated offsets. For h=2, g=2048 it is 1/2. Summing over
ordered tuples must preserve their multiplicities. The calculation
assumes the physical average has already been identified.

## Two production boundaries

For 6.2.2.5.1.3 the construction in 3be240ffd and InteriorHistory
requires defining the program with inactive rows off support. Take
support at b to mean occurrence at b in a retained trace. Restrict
each component to supported source and destination pairs, preserving
every needed edge and decreasing nonnegative component sums. This
avoids any need to invert an address on an unreachable state. At
b=9 retain the destination bit for previous=0, at b=10 read that
bit on the source and clear it on the destination as at 28d1f6740.
Use PhysicalDate.inactive on every discarded source. For a retained
source read the installed block at 10−b and the unique flag. In an
ordinary row use the incoming change, taking plain at zero and keeping
or consuming a nonzero change. At first use incoming zero and the
mixture. In particular PhysicalDate.first.steps quantifies over
**all** ChangeSource witnesses, even for zero rates. A positive-trace
argument alone gives no steps for these. Require the physical step
construction for every alternative, or prove a zero component meets
its link, support and cost conditions there. This is a condition on
the program construction beyond corrected marks.

For 6.2.2.5.4.1.5.7.1 the tariff argument of InteriorTariffKeys
covers j<t≤35 with a site cap for **each** call. Apply priced_sel
before identifying any marker prices. Separate the direct and outer
ports, use one site per valid Grid key and index markers by the keys
themselves. Reuse a site across monomials. This gives the two role
implications and injectivity by construction. A kind need not be
injective. Keep the family and shape coefficient at the very same
coverage used by Words.complete. For the ten installed coordinates,
the clamp gives numerator positivity, the cap gives marker_cap,
and a pointwise bound passes to the flag maximum only when this
call occurs in that maximum. Require both singleton cost inequalities,
the marker comparison at P/2048, and donor bounds for both singletons
and every marker. A cap on the four representative arrival rows alone
does not imply the per-call cap. For example a fifth independent
coordinate could be 65537 while all four are 32.

I would leave these last two production rows open pending explicit
coverage of the universal inputs above. The conditional composition
is sound. Neither counterexample to an inference asserts failure of
the installed data.

### Closing the zero component case

At 5efba78c4, suppose a whole change key (d,qadvance op W fi.f)
is unused. Set its component identically zero. For ChangeSource.plain
and old take mode zero, stored by the head of the list. For localOp
take mode d, stored by its membership proof. Take side constantly
false. Nonnegativity is reflexive, link has impossible antecedent and
both sideCost sums vanish term by term. Thus cost follows for any
pointwise nonnegative physical pair. This needs nonnegativity of the
installed row even at empty buckets. A Fits upper bound by itself
does not supply it. For a used key require uniqueness or compatibility
of its witnesses before reusing a component across sources. Restriction
to supported pairs above is the same mask on every summand at fixed
source and destination, so mixture domination is preserved by the
same restriction on g.w.
