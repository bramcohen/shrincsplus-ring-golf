# Live links for the matched nonce column (R.14.1)

Fix the decoded kernel, the reserved prefix, and the matching supplied
by the per-base counts. Write `π = liftedPerm2752`. On a member `u`,
write `e = liftedMove2752 u = π u.val` and use
`liftedMemberTab2752`. Let `O = orderedData d (offerInputs input f)`
and `P = directPlan hb Q sites O`. The two conclusions needed by
`liftedRoom` are

    allRowMask T a input hb X b i j (unshuffle T a _ dk.N e).1
      (decoded T a _ dk base e) e.2.2.1 = P.mask i j D u

    ¬ P.mask i j D u q →
      physical (key i j) (sites (key i j)) e.2.1.1
        (joinWords (decoded T a _ dk base e)) e.2.2.1 q =
          P.fixedTable i j D u q.

The following identifies the decoder coordinates when the kernel
base is the raw table, as in `forward_decoded_same`. Take

    rawTicketBase t := t.2.1.1
    e₀ := freshAtMember F T a D Q (Fin dk.N) fresh same u.

By `unshuffle` and `stripPrefix`, the base, table, and slot read by
`decoded T a _ dk rawTicketBase e` are exactly the raw table,
table, and slot projections of `e₀`. The label is therefore

    label (dk.dec e₀.2.1.1 e₀.2.2.1 e₀.2.2.2.2).

Use this decoded value once in constructing the posterior row.
Its seed is the first projection. Its salt words are the second.
If the row uses `posteriorData`, the observation's starts must be
the starts of the salt words from this same decoder slot. Under
that equality, `posteriorSalt` removes `writeStart`. Seed agreement
must come from the underlying row constructor, since `posteriorData`
updates only game and salt. These equalities give `Pinned.words`.
`Flat` is needed for the all-row count and supplies no per-row
agreement on its own.

For the remaining six fields of `Pinned`, constant reads chosen
before ordering give `one` and `two`. A single base menu chosen
before building the ordered rows supplies `recorded`, `examined`,
`keep`, and `fixed`. These are equalities of the specified row data.
Overwriting arbitrary existing rows afterward does not identify
their previously compiled masks or establish their reader results.

For the first conclusion, `liftedPerm2752_raw` gives
`e.2.1.1 = u.val.2.1.1` and the member accessor gives
`e.2.2.1 = MemberTab.tab u` by reduction. Rewrite these fields and
`Pinned.words` in the left side. Use `AllRow.mask_congr` with the
remaining six equalities to replace the base point owner and menu
with `pointAt d f u` and `(d.row u).input`. Then use
`AllRow.memberMask`.

For the second conclusion, perform the same raw, table, and word
rewrites. The row of `O` is the row of `d` by reduction.
Apply `AllRow.memberFixed O hb Q sites u i j q` to the off-mask
premise. No fixed-table equality is needed at a coordinate in
the mask. For the winner version, transfer the two conclusions
with `winnerMask` and `winnerFixedTable`.
