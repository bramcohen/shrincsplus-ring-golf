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
