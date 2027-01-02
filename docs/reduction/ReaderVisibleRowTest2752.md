# Fees and available marks at the ordinary reader keys

This connects the live balance identity of ReaderVisibleBalance2752
and the ordinary ask coordinates of ReaderFreeSnapshot2752 to the
existing MarkCapacity fee and edge predicates. All statements here
keep the same observed suffix indices.

## Fee sum

For a physical leaf L, game g, atom u and rows r, write

    v j = L.physical.walkViews pg a g u j
    U = row7FreeSet L.physical a g u
    F = univ.filter (fun j => MarkCapacity.route (v j) = inl 6).

The exact fee statement is

    feeTotal (L.stream pg a q g u) r =
      (F.card : ℚ) * floorQ +
        Σ j ∈ U, (actionTable2752 (r (snapVisibleKey (v j)))).fee.

At a snapshot s, unfold route on an ask. A right route occurs
exactly when isRow7FreeSnap s holds, and it carries
snapVisibleKey s. The other route is inl 6 for unframed padding
(before the cache check) and unframed nonpadding uncached Form;
it is inl 0 or inl 11 in every other case. Thus routedFee is the
sum of the row-six indicator times floorQ and the right-route
indicator times the fee at the visible key. Prove this by cases
on s and its constructors and the four route tests, using the
three existing constant fee lemmas. At suffix index j, replace
the full stream at Suffix.idx j by v j using
PhysicalTag.views_eq and the definition of replayViews.
Sum the pointwise identity and use Finset.sum_ite and the
constant sum on F. This argument keeps duplicates among suffix
indices even if two indices have the same key. The affordability
test has already been eliminated from the fee by charged_fee,
so it must not be inserted into the sum over U.

## Available word

Fix the same matched copy c as in ReaderFreeSnapshot2752. For a
key k and word w, the following are equivalent.

* Edge L.desk r (L.stream pg a q g u) u.2.2 k w.
* There exist j, an ordinary query y, and history es such that
  c has Ask y es at j; y is unframed, nonpadding, uncached and
  not Form; k = (c.entries es,y); the row ticks at k fit in
  visibleBalance r (c.entries es) + 1; and
  (tapeAt c.tape es).toFin = w.

In the first direction unfold Edge and Available. Replace the
full stream by v j and use the right route iff to obtain a free
snapshot and its exact key. The reverse snapshot theorem gives
the ordinary Ask, key equation and tape word. Liveness follows
by constructor disjointness. By matched_visibleFunds the funds
are the balance of c at j. Rewrite its history by the Ask
equation. Convert the tape word using BitVec.ofFin and toFin.

In the second direction apply row7Views_of_matched_ask to
the supplied tests. The route iff, key equation, and
matched_visibleFunds yield Available at this same j. Use
matched_ask_tape_word to identify the mark word with w.
The route statement concerns a tape word even when a prescribed
reply takes precedence in the ordinary service.

These two equalities substitute directly into total_paid and
the mark feasibility theorem. At fixed rows the exact remaining
allocation constraint is on distinct selected words per key.
The fee sum itself is over all occurrences, including expensive
rows where the balance rule rejects the bid. The aggregate
population inequalities require separate estimates.
