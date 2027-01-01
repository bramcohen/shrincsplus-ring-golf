# Genuine seed and salt exchange (R.14.1)

For the second permutation in NonceDirectLaw2752 let I = Loc ⊕ Message.
Use a partial matching R : D → I → Prop, single valued in both
directions. At q the new table takes the old word at the unique matching i,
or its own old word if none. Conversely the new auxiliary word at i takes
the old table value at the unique matching q, or its own old word if none.
In either direction matching twice reads the starting word. In the unmatched
case both passes are identity. Hence this operation is a permutation,
including when D omits some addresses. In particular the unused seed
locations are kept, not discarded from the count.

Take R q (inl l) iff form l = .seed and q.val = deepQuery (seedCell sk l).
Take R q (inr m) iff q.val = saltQuery sk m. In either case the auxiliary
index determines q by Subtype.ext. In the other direction use cell_inj and
encode_eq followed by the first projection for seed cells, saltPayload
and saltWire for salt cells. Cross equality contradicts low bytes 231 and
2. By seed_gen and saltWire every matched query is Gen sk.

Let A be any mask avoiding Gen sk, h a table, v auxiliary words and z
another table. Write W(v,h) for the table projection of this permutation.
For unchanged v we have

    W(v,overlay A h z) = overlay A (W(v,h)) z.

Indeed a matched q is off A, and the unmatched case is immediate. Apply
the usual install at installationSeed sk to W(v,h), with raw held fixed.
Install commutes with the same overlay by splitting into requests and
nonrequests. On requests use Fair.fill_at and request_gen, off them
use untouched. This gives the exact physical commutation identity
of NonceDirectLaw2752. To see this physical is the replacement of #567,
requests have low byte 1, so the two sets of writes are disjoint.
On matches use untouched and the matching equation. Else use fill_at
on requests and untouched elsewhere.

The equivalence between (Loc → BitVec 256) × (Message → BitVec 256)
and I → BitVec 256 is by cases. Conjugate the permutation by it and
keep all ticket, prefix and ordinal components. The new source uses
exactly the new table at the same raw ticket, and has the old coin.
This proves the installation and tape identities without hypotheses
about the selected row.
