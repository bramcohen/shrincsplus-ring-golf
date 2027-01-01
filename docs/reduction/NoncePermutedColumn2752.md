# Column law after matching the nonce rows (R.14.1)

Let `E` be the full prefixed ticket space, `c : E → Coins` the coin
projection, and `O : E → Half → Half → Tables D` the original
installation. Fix a template `P` on the old eligibility predicate.
For each key column, the all-row coordinates give a sampler `s`
with the count

    # { (e,z) // (c e, s i j e z) = (coin,y) }
      = # { e // (c e, O e i j) = (coin,y) } * # (Tables D).

The two live links give, at `u` live and `π = liftedPerm2752`,

    s i j (π u.val) z = overlay (P.mask i j D u) (P.fixedTable i j D u) z.

To see this, reduce the sampler to an overlay of the all-row mask
and the physical table at the matched row. Rewrite the mask by
`orderedLiveMask`. At a masked query both sides read `z`. At an
unmasked query use `orderedLiveFixed`.

Define the sampler for `ColumnLaw P c O` on the old rows by

    sample i j e z := s i j (π e) z.

Its live equation is the displayed live equality. Its count
follows by reindexing the full sample side. The permutation
`(e,z) ↦ (π e,z)` has inverse `(e,z) ↦ (π.symm e,z)`.
It restricts to an equivalence of the two indicated fibers since
`liftedPerm2752_coin` gives `c (π e) = c e` for every row. This
reindexing leaves `O` and its fiber on the right untouched.
The full permutation is the needed input. The embedding of only
the live rows, as in `room_of_transport`, gives the one-sided
injection used for Room.

This yields a lifted column law with the same two live equality
premises as `liftedRoom`. Use `orderedLiveMask` and
`orderedLiveFixed` to specialize to the ordered template, then
`winnerColumnLaw` to transfer to its winner template. Construct
the `Pinned` witness by reflexivity on the existing `pinData`
and `fixedReplies` recipe. On this concrete recipe the only
probabilistic inputs are the decoded kernel, its Flat marginal,
the eligibility counts for the same kernel, and the site cover.
For reuse on an already constructed posterior reader record,
the row identifications in NonceLiveLink2752 must hold for that
record.
