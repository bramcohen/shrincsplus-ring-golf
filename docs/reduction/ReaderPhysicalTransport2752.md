# Transport retained cache reads to the trial hash

Work in Nonce.Count with a fixed D containing Bank.book. Write
LocalReads D p q g for equality of q and g on the queries in D
permitted at leaf p. The two claims about a single fill are

```lean
theorem replayAt (hb : Bank.book ⊆ D) (same : LocalReads D p q g)
    (tag : Chain.Header p f.header) (e : ℕ) (he : e ≤ 7) :
    f.node q e = f.node g e

theorem AtRank.transfer (atI : AtRank q zeros o t i f)
    (hb : Bank.book ⊆ D) (same : LocalReads D p q g) :
    AtRank g zeros o t i f
```

At each replay step, both the pair request and every unary request are
one-block queries carrying the unchanged header. Bank.included therefore
gives membership in D, and Chain.allowed gives permission independently
of the two input triples. Apply Fill.node_eq to these requests in the
q trajectory. This needs no assumption about the g trajectory.

QuarterAt is independent of the hash. In a half rank retain the same
two physical children. Each has AtSite, hence the actual header by
expanding the nested radices of packed and comparing Packets.pos.
Apply replayAt at zero to each child and compose its equality with the
retained left or right load. This proves the second claim.

For an offered place, Block.fromOffer selects a snapshot from some
witness hash k. Its history certifies every live rank at k once that
snapshot's operand equalities and small bound have been proved.
Transfer each such rank to the trial hash using the agreement in
retainedAt. Apply Block.labels_at, using the same live set and fill
function to witness FilledSlots. No identification of the two histories
is involved.

For a distinct place z, equality away from p implies LocalReads at z
because a permitted query classified at p would imply p = z. The raw
blocks coincide by physicalBlock_off. In the nonempty case their fills
all have the snapshot header by construction, including the fallback
pointer case. Thus replayAt gives equal labels for all indices and
degrees. Map congruence proves equality of values. Case analysis on
the common chosen index and membership gives equality of selected
labels. In the empty case both lists are empty and there is no choice.
Use Block.agrees with the supplied off-place hidden predicate equality.
This proves transport for any fixed rule reading the pointer from a
snapshot. It does not prove that the rule covers every selected owner.
