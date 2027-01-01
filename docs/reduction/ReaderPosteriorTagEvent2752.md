# Event of a fixed fresh posterior tag

Use posteriorTagRow and posteriorObsHead at 8f5a6574f. The
constructor for a positive tag remembers exactly five data fields.

    (raw table, dummy secret key, spliced table, coin index, fiber table)

Call this projection posteriorTagData. It is injective. In the
forward leaf the only additional coordinate is the point of unitDraw,
and the terminal Block.finish stores precisely the table that its
key projects. In the two selector supports the additional fields
are strict positivity proofs. The live-leaf proof and these two
support proofs are proposition-valued, so proof irrelevance removes
all remaining choices. Equivalently destruct both sigma terms,
recover the five equalities by product constructor injectivity,
substitute them, and finish by reflexivity.

For a fresh row e use `x := posteriorRowValue … e` and
`g := posteriorRowShifted … e`. For a fixed positive tag b, the
equation `posteriorTagRow … e = some b` is equivalent to

    e.raw = b.raw
    x.dummyKey = b.dummyKey
    spliceMsg g x.dummyWords = b.table
    e.coinTicket.val = b.coinIndex
    x.fiber = some b.fiber.

For the forward direction, reduce the if to the live branch and
the option match to the chosen fiber. Apply posteriorTagData to
the equality of the two tags. Each data projection of the
constructed tag reduces to the corresponding displayed value.
In the two branches that produce none the asserted equation is
impossible.

For the reverse direction, tag b is supported by the normalized
forward leaves, hence its key satisfies usable for
`LogRows.failure hb C`. By LogRows.at_key this is usable for
`decisions hb C b.table`. Rewriting with the third equality and
paidDecisions_spliceMsg makes g usable. Thus the row takes the
live branch and its option match takes the branch with b.fiber.
The five equations give equality of the resulting tag data,
so injectivity gives the required tag equality.

On this event, posteriorDecoderAt_spliceMsg identifies the decoder
at g with the decoder at b.table. The first raw equality selects the
same raw table as the tag's decoder. Consequently posteriorObsHead
equals (r, H) exactly when the decoded salt words have the start
table r and the actual message words, passed through the decoder at
b's raw table and tag table, have option table H. This is the
event whose fixed-tag factor is posterior_fixed_mass.

## Ticket fraction and decoded slot reduction

For the cardinality ratio of the fixed tag and observation, restrict
to the exact raw index and coin index in posteriorTagData. Use the
row product

    Tickets T.p × Tickets rawMass × Tables D × Tickets coinWt × Fin N.

For any event on the last table and slot coordinates, the
restricted subtype is equivalent to

    Tickets T.p × Fin (copies rawMass raw) × Fin (copies coinWt coin) ×
      {p : Tables D × Fin N // event p.1 p.2}.

The map keeps the first ticket and the last table and slot. The
two selected ticket indices become elements of the displayed Fin
types by rewriting the raw and coin equalities. The inverse
restores each raw and coin index and keeps all three tickets.
Substituting the raw and coin equalities proves the left inverse.
The right inverse is reflexive. Cast the product cardinality to
the rationals and cancel the first ticket cardinality. For a tag
b this cardinality is positive, since b has an underlying forward
leaf of positive weight and its number of tickets is positive by
copies_cast. The two remaining ticket ratios are rawMass raw and
coinWt coin by copies_cast and tickets_card. Thus the reduced
table-and-slot fraction is multiplied by exactly those two weights.

At fixed raw index, for an event E h x on decoder outputs the
table-and-slot fraction is

    card {p : Tables D × Fin N // E p.1 (dk.dec raw p.1 p.2)} /
      (card (Tables D) * N).

Split that subtype by the table coordinate into the dependent sum
of the slot fibers of E. Apply DecodedKernel.event_count separately
at each h, factor out N and cancel using its positivity. Convert
the sum over the constrained output subtype to the conditional
sum over all outputs by sum_filter. The result is the ordinary
table average of the posterior weight with the output event E.

For the fixed tag and observation, E pins the dummy secret key
and option fiber, restricts the starts of the salt words, fixes
the splice against the target table, and tests the decoded
digest observation. To reindex the constrained output subtype,
send (h, seed, salt, key, dummy, option) to
(salt with its start equality, seed, (dummy, h) with the remaining
two tests). The inverse rebuilds x with the fixed key and some
fiber. The two inverse laws follow from the two fixed-coordinate
equalities and product extensionality. Converting the subtype
of the last two tests to conditional sums yields exactly the
left side of posterior_fixed_start_fraction.

Finally the tag weight is the raw weight times the reciprocal
secret and table cardinalities, times the coin and fiber weights.
This follows from the forward root leaf product and prodDraw.
Combining the three reductions gives the count at the rational
start and digest factors. The comparison to gameAt/optionsAt
uses the identity of the physical slot input with the normalized
reader scan and the uniform start field of config.

## Probability form of the row count

Define the reader's target decoder at a tag as posteriorDecoderAt
on that tag's raw table and spliced table. Keep the normalized
rational row fraction from posterior_row_fraction.

For the start table, probOutput_tab expands its uniform draws
into one factor per message. Apply saltP_prob to each factor.
The product of saltP is the inverse cardinality of Starts by
Fintype.card_fun. For the option table use probOutput_tab and
decP_prob. Its rational point factors are the cardinality ratios
in posterior_row_fraction. ENNReal.ofReal_prod_of_nonneg applies
to both finite products. Nonnegativity of the tag weight and the
two rational factors lets castQ carry their product to the
product of the three ENNReal factors. The result also holds
when any option point has zero probability.

For the exact ConcretePopulationSpec.freshRowCount field, replace
the subtype cardinality by the univ.filter cardinality using the
identity equivalence on the underlying rows. Its start law for
gameAt is uniform by the r0Dist field of config. Its options law
reduces to the target decoder if the physical slot input at b is
posteriorScan at the tag's raw and spliced table. The remaining
failure argument is already the paid normalized failure at the
tag key and reduces to decisions by LogRows.at_key. This is the
only slot equality used in converting the count. It is supplied
by the carry/panel construction when that construction is fixed.
