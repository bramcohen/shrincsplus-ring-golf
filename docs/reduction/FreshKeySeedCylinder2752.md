# Freeze the seed with the keyed stage prefix

The scan coordinate depends on the message seed. Agreement of just
the keygen replies does not establish `hscanQuery_key`. For
example, even an empty key computation fixes no reply, and two
tables can give different low seed limbs for the same message
and stage index. Use the following cylinder for the keyed inputs
of `StageTraceCyl`.

Fix a representative table `g₀`, a message `m`, a secret key `sk`
and the keygen computation `top`. Let `S` be the union of the
domain of `keyView top (m,g₀)` and the singleton of the seed
coordinate, if the seed belongs to `D`. In the off-domain case
the second set is empty. On `S` freeze the values of `g₀`.

For a table in this cylinder, restrict agreement to the key view
domain. `keyView_eq_of_cyl` fixes both `keyRead` and `keyView`.
Every key query in `D` belongs to `S`, from its entry in the
representative's key view. Thus `keyedView tree0 top` and
`keyedView mark0 top` fix the tree and mark to their representative
values. The starting state depends on the key and message, so it
is the same for all these tables. The seed reply agrees because
its coordinate is frozen if present, and otherwise `hashOf_out`
gives zero for both tables.

Given agreement of two evaluated runs at time `n`, project to
their states. Rewrite to the same starting state, tree, mark and
current state. `scanAt_congr` transports the `ScanAt` certificate
with the same history, using only the common seed reply. Apply it
in both directions. This supplies `hscanAt_local` for every cut
and time in its stated range. `index_congr` uses the same seed
agreement to give `hscanQuery_key` at the selected cut.

For a representative at a live installed cut, `SeedSeen` places
the seed outside `D` or among the already observed signing or
keygen queries. Hence every member of `S` is already in the
domain of the representative's combined transcript at that cut.
If another table has the same combined transcript, its value at
each coordinate in that domain agrees with the representative.
Thus the new cylinder condition is implied on the original
transcript fiber. Its inclusion in the cylinder lemmas introduces
no extra condition on that fiber and makes no claim about an
unused ordinal. The live seed theorem can supply `SeedSeen`
after the installed `Top.root Top.scanFull` specialization.
