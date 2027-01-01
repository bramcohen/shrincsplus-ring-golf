# Adaptive link inputs for the installed pool (R.13.7)

Use the same LocalPool E D N as WalkGates.hL_pop_of_localPool and
N ≤ 2^127. Fix usability Us and a proposed L false off Us. The
exterior predicate UsE e is existence of a suffix d for which
Us (e.1,e.2,d). This is the least possible such predicate. In each
of its fibres and for each pair of halves take the full suffix tape,
including suffixes on which Us fails. No conditioning on Us is allowed
inside a count.

Reindex Tp N by Population.Words N via pointwise BitVec.ofFin with
inverse BitVec.toFin. For each exterior and each half pair assume
a path cover by these adaptive events on Words N.

* Each i : Fin N has an event first i with ReadAfter True (first i)
  (floorQ^2). A read targeting a single full word suffices.
* For each v < u there is an event two v u and three events
  three v u j, j : Fin 3. For each separately require a prior event
  and two ReadAfter tests starting at True and ending at that event.
  One rate is floorQ^2, the other is h2_2752 for two and h3_2752 for
  each three. Allow either order per event. The prior may differ
  among the four tests. Gates, targets and hit times may be adaptive
  as in Uniform2752ReaderPopulationPair.
* Whenever L holds, some first i holds or for some v < u at least
  one of its four events holds. No conditions are needed at v ≥ u.

Set Nonterm i to first i and PairEv v u to the union of the four
events, pulled back to Tp N. Reindex the indicator sums by the
equivalence, including the cardinalities. Use first_bound for
Nonterm. For PairEv the union indicator is bounded by the indicator
of two plus the sum of the three indicators. Apply paired four
times. Summing gives exactly

    floorQ^2 * (h2_2752 + 3 * h3_2752) * card (Tp N).

In particular the third position has no added N factor. The single
gate occurrence in ReadAfter pays for its search. Thus these data
supply UsE, hUsE, Nonterm, PairEv, hcovL, hntL and hpairL of the
winner interface and hL_pop on this same LocalPool. No disjointness
or independence of the four events is necessary. This discharges the
counting part conditional on genuine adaptive events covering L.
It does not produce the installed machine implication for a chosen L.
Taking L empty would merely move that obligation to every eligible
machine path. Conversely no unconditional count for arbitrary L can
hold. At N = 1 with all copies usable and L true everywhere on a
nonempty pool, the required fraction 1 exceeds 6 floorQ^2.
