# Row-seven fee count on the observed installed grid

This is the specialization of the replay count in ReaderVisibleReplay2752
(#671) to the actual tagged grid index. Fix the installed parameter Q with
6 ≤ Q, its actual signed direct rows and back table, and one
`TaggedPaidGrid` point g. Put `x = gridPaidCopy ... g`, `c = paidCopy ... x`
and `u = gridObs ... (g.carrier.val, g.halves)`. The indexed classifier uses
that very carrier g.carrier. Let L be the same leaf used by the copy's
desk, with the tree equality and response match

    c.tree = L.physical.tree programs a (Q - 2)
    c.Matches L.desk

Only the response match and tree equality are needed at this step. In
particular the observation uses x.game directly. The digest and lookup
in `u` are c.digest and c.lookup by unfolding `gridObs`, `gridPaidCopy`
and `paidCopy`.

## Tree equality from the live tag

For tagLeaf at a paid index i, the equality of the keys follows from
`member_key d hb Q xs tags align i`. This theorem includes the default
pair branch when the member scan fails. The coins come from
`(align i).2.2`. Both trees unfold to `treeAt` with the same program, a
and Q. Rewrite by the coin and key equations. This proof uses
`MemberAlignment` alone, with no observation of the signing row game
or salt start. When working with the seeded projected tag record,
`tagLeaf_unshift` identifies the resulting leaf with the original.

## Tape and count

The observed tape is `joinTape Q prefix x.suffix`. For suffix index j,
`Panel.suffix` evaluates the full tape at j.val+4 and takes `BitVec.ofFin`.
This is the same index as `Suffix.idx j` by commutativity and Fin.ext.
Apply `joinTape_tail` to read the word at index j in x.suffix and cancel
`BitVec.ofFin` with the conversion of the readout to Fin.

Use `Nat.sub_sub` to identify Q−6 with (Q−2)−4. Transport the copy over
this equality. Its tree, head and lookup are unchanged, its tape is
reindexed along the cast, and `Matches` and its full path are preserved.
Each transport statement follows by cases on an equality between two
generic lengths.

Apply `row7FeeSet_card_of_matched` to this transported copy.
`gridPaidCopy_run_installed` supplies the ordinary source run, with
`run_cast_length` transporting it to the horizon of the panel.
`installed_upper_unframed` supplies the actual upper-header premise.
The remaining arguments above identify the same tree, tape, digest,
lookup and response desk. Thus at the exact grid atom

    |r6ActiveSet B GD g.carrier| ≤ |row7FeeSet L.physical a x.game u|.

Multiplication by the nonnegative floorQ and
`rowFee_r6Row_le_card_floorQ` give the installed fee bound by the paid
row-seven fee set. The eventual bound by `rateSum` uses the existing
row-seven pricing condition. Choosing a desk that matches all copies
and proving the mark residual remain separate installed obligations.
