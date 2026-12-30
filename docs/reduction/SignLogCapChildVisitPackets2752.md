# Tip packets on the physical and normalized visits at 2,752

## Approach and estimate

Fix one hash function g, a height h, the first physical seek u and
the normalized seek v. Write L = h.count and C(j) for the installed
capacity. Compare the inputs of each *live* tip. This proves equality
of the queries before applying g. For a single requested tip there
are eight three-word input records and two selected menu bytes.
The proof uses congruence of the chain functions. It does not expand
their rounds or charge a new machine instruction.

## Inputs of the two visits

Use the following facts on the same pair of states. They correspond
to the projections of ComparedSearch in SignLogRingTwinSearch2752.

* The two SearchStart witnesses give the AtSeek records. The rows
  projection is SameRows. For i in {0,1}, take byte 6 of record i
  and rewrite with AtSeek.digit on each side. The resulting equality
  is on the byte at 5120+i, exactly degree i. Byte 7 is unused.
* The offer projection gives equal words at 4320. This identifies
  both the position in the final query and the MenuMiss.header used
  by chain. The labels projection gives equality of lanes 0, 8 and
  16 at Row2.dst .labels r for r < 8L.
* Require the same read-only menu bytes. Table bounds alone give no
  equality. For the usual two entries this follows from High with a
  common base. On the physical side Start.retry.carry.high reaches
  the entry. On the normalized side use startup high memory followed
  by decode_above and install_above at ownerStart. Setting the PC
  changes no bytes. High.of_retry transfers this equality from the
  normalized ring entry to its seek. All relevant addresses, including
  their aligned word bases, are at least 0xff6000.

In particular these facts concern both supplied states, without a
choice of two unrelated successful paths. The comparison can be
applied directly to the projected fields. It needs no equality of
the full machines, the scratch region or the inactive owner suffix.

## Packet proof

For L ≤ j < 2L let o = j − L. Then o < L. For b,e < 2 write
r = 8o + 4b + 2e. The two addresses at MenuMiss.row o b e and
that address plus 32 are Row2.dst .labels r and the next record.
Both indices are below 8L. Reading the three lanes at each address
therefore identifies the two arguments of the initial absorb.

For k < C(j) use tipLimit on the installed frames to obtain k < 616.
The menu bytes at 0xffb400 + 2k + b then agree. The two nonce bytes
used by a quarter chain have the same address formula at the selected
key, which is below 25 by the physical Menu.Table. Thus both degrees,
the nonces, the header and the two input triples agree. Serial numbers
depend only on o, b and e. By the definitions in SignLogCapChildChains2752
both quarterValue results agree, then both halfValue results agree.
This proves equality of the full ordered endpoint pairs. Substitution
of the common position, owner and pair in tipWords gives equality of
the actual tipQuery packets. At an internal node, joinWords depends
only on the common height, node index, position and two labels, so
joinQuery agrees for every ordered pair.

Apply the two tip equalities at indices k and k' to transfer a query
equality in either direction. Equivalently the functions on Fin C(j)
are equal by function extensionality, so their injectivity propositions
are equivalent. Quantify over j to obtain TipUnique in either direction.
The same argument works for DistinctPairs by tipUnique_iff. This
transfers a supplied distinctness fact. It does not establish that
different menu indices give different endpoint pairs for arbitrary g.
