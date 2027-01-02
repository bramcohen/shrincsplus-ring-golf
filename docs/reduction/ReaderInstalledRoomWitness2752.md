# R.14.1. Supply capacity for the installed Reader plan

This port uses the probability argument in ReaderRoomRoute2752
at d74c1587e1b2e6e7d29d8a2a95ddccc1ec57b356. The relevant
population interfaces have the same declarations at the two
pins b3f589989ca68a78ae6d4afb5d27879095531070 and
f490388a8905af3ce8f8badea8637b0502dc5871.

## Construct the exact capacity witness

For the fixed signing input and selector, put
`T := (tg a Q input sel).T`, `F := F a Q input`, and
`D := domain a Q`. Use `InstalledPosterior.decoded a Q input`,
`InstalledPosterior.flat a Q input`,
`installedFresh (input := input) (sel := sel)`, and
`installedFresh_same (input := input) (sel := sel)`.
For the column-law base on `FixedTickets T a (Tp (min 4 (Q-2)))`
take `fun t => t.2.1.1`. The coin, the prefix slots, and the
ordinary table remain in their original domains.

Let `d` and `f` be the actual data and owner reads on the
member type under this same `liftedMemberTab2752` instance.
With `MaskFields` for `d`, apply `orderedMaskColumnLaw` using
the bindings above. The law is on
`directPlan (bank a Q) Q (sites a Q) (orderedData d (offerInputs input f))`.
Its `room (Q - 6)` is definitionally the required
`SignedRow.Room` with those direct rows and sites. This leaves
the original `coinAt`, `originalAt`, independent-table factor
and active pool size in place. The witnesses in the old
`projBase` through `hfix` interval of
`ConcretePopulationSpec` are stronger than this consumer needs.

For the concrete recipe use `pinData ... b d₀`. Its seed and
full signing salt reduce to the two projections of
`movedLabel`. Its four menu predicates reduce to the
corresponding fields of `b`, so the five `MaskFields` proofs
are reflexive. If the final reader also uses `posteriorData`,
apply that update to `d₀` before pinning, and build the ordered
cache after pinning. The posterior update sets the game and
writes the supplied start into the salt. Pinning retains the
game and supplies the full matched salt. To identify its start
with the specified observation, check the supplied start
against the low part of that same salt. Uniform marginal counts
alone cannot identify a particular row's salt.

## Replace the source fields at their consumers

Put the capacity field immediately after `d` in both
`ConcretePopulationSpec` and `InstalledRows`. Its type has
the same local member instance as `ConcretePopulationSpec.rows`.
In `installedPopulation` the decoder, freshness and member
instance reduce to the fixed ones above, so the capacity field
passes through directly. Keep `ConcretePopulationSpec.room`
as the accessor used by `back_phys_and_readout`.

For `winnerSpec`, instantiate `winnerRoom_iff` with
`input`, `S.d`, `f`, the same bank, `Q`, and the same
sites. Its right-hand side is capacity for the ordered plan.
The existing `ordered` hypothesis identifies those data with
`S.d`, so `S.room` proves the right-hand side. Apply the
reverse implication to fill the new winner field. The
`winnerSpec_data` statement remains the same by reduction.

The actual fallback is then chosen for the winner's plan and
used both in the physical transfer and the readout. No equality
of fallback choices is required. The original observation and
tag counts, release predicates, and certificate premises still
need their own proofs on these same member data.

## Compose with the seed-refined row count

Take the selector, proposal, observation, and physical panels from the
installed seed-refined count. On a member, dropping the prefix from
liftedMove2752 gives freshAtMember by definition. The kernel base in
movedLabel selects the raw ticket of this same moved row, and unshuffle
selects its table and the second component of its prefixed slot. Thus
movedLabel is the pair of the first two fields of rowValue at
freshAtMember. In particular its full salt has starts equal to the
first field of that row's obsHead. The matching theorem also proves the
fresh flag at this member, so the proposal yields a tag.

Use the physical game of that proposed tag in posteriorData, and use
this same full decoded salt as its salt source. The fallback tag used
to totalize the game function is immaterial on members because the
proposal is present there. Then apply pinData and order using
offerInputs at pinnedReads of the owner reads. The pin installs the
exact seed and salt above and retains the supplied game. The ordered
cache update retains those row fields. This gives both the full salt
and start identity on the rows passed to InstalledRows.

The resulting population constructor uses installedPinnedRoom for the
ordered room and seeded_panels_count for the active observation count.
Its data and order proof can be used at the existing winnerSpec
entry. The input DirectData, menu, owner reads, and physical desk
family still come from the installed supplier work. This construction
does not assume a preproved count or room for those parameters.

## Field identity through the winner construction

The installed population constructor puts the exact seed, full salt
and proposed game into its ordered input rows. In winnerSpec,
winnerData updates the accepted predicate and paidOrderedData updates
the cache, quarter examination and ticket catalog. These updates
retain the row seed, salt and game. The subsequent scanInput sets the
normalized pair, directSource assigns the selector, catalog and
accepted predicate, and MenuSource.build updates the menu input.
These projections also retain the seed, salt and game. Thus the
fields established for seededOrderedData hold for the final
directRows used by the winner, including the start projection of
its full salt. On a member that proposes a tag, seededGame reduces
to the actual physical game at that tag.
