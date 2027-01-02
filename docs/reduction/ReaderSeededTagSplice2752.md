# Recover the unshifted tag record from the seeded proposal

This transcribes the splice identity in ReaderVisibleSeed2752.md (#667)
and the record projection proposed in ReaderVisibleReplay2752.md (#671).
Use the installed seed and forward leaf already kept by the enriched tag.
Its count and proposal use the original forward leaf throughout.

Fix the domain D, the quarter-domain inclusion `book`, the seed S and a
table h. Let `d` be the dummy message table and `M = msgCoordinates`.
Write `φ = phiShift D book S`. The exact wordwise identity is

    φ (spliceMsg (φ h) d) = spliceMsg h d.

## Words used to determine the permutation

Each member of M has byte 3 by `msg_low` and `Finset.mem_image`.
An installed deep packet and a quarter ring packet each have byte 231.
For a deep packet use `deep_low`, and use the bound on `Bottom.packet`
to remove the modulus from its BitVec encoding. For a ring packet use
`ring_low` and the bound on `Ring.packet`.

More generally, set z to any table and compare the two extended masked
hashes of z and `spliceMsg z d` at any query outside M. If the query
lies outside D, the hashes use the same default. At a query in D, the
quarter mask either blanks both entries or leaves them alone, and the
splice is the identity at that entry. Specialize the comparison to
`packet (U S oldHash) l` in `Installed.labels_eq`. This proves equality
of the two actual label functions. Each pair of `deepZeros` reads only
that label function, at its two locator coordinates, and so the zero
functions are equal.

Consequently `phiShift D book S (spliceMsg z d)` and
`phiShift D book S z` read through exactly the same `cellSwap`. This
swap fixes M pointwise by `cellSwap_off_quarter` and the ring byte.
It also preserves the complement of M: if the image of a coordinate
in the complement were held, the image would be fixed by the swap.
Applying the swap again gives the original coordinate, a contradiction.

Split the two table functions at a coordinate's membership in M. At a
held coordinate both sides of
`φ (spliceMsg z d) = spliceMsg (φ z) d` return the same dummy word.
At a coordinate outside M both sides return z at the swapped
coordinate. Take z = φ h and use `phiShift_involutive` to obtain the
displayed identity.

## Record used by the visible match

For each forward-leaf record b, keep its raw table, coins and selector,
and replace `b.spliced` by `φ b.spliced`, using b's seed. Then:

- `cleanTab_phiShift` gives equality of the old and projected clean
  tables. In the definitions of `TagRecord.pair`, `.carry` and `.key`,
  the only change is this table. Rewrite by that equality.
- The tag leaf made from this record at any fixed desk is identical.
  Its carry, coins, public key and selector are identical.
- On a live row whose proposal has forward table `spliceMsg (φ h) d`,
  the projected record's unshifted table is the exact `spliceMsg h d`.
  Given the same raw, coin and selector coordinates of the installed
  proposal, this is `freshTag` as used by `LiveTagDecode`.

The record identity lets the physical slot count use the original
forward leaf. The projected record supplies exact ordinary words for
the same tag and panel. Gate rules and receipt matching still require
their own installed proofs.
