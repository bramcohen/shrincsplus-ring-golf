# From paid digests to a common first owner seek

Fix a successful top result and a BootProof.Returned witness for that
result at h. Use the real T.S and the projected owner hash f = mask p h.
For any two salts and digests, each picked at p, we obtain prefixes from
the two isolated owner starts to the first seek. Each is of length at
most 33688580 and uses f. At the seek we get the respective SearchStart,
Prepared and FreshCounters, and jointly OfferBase, SameLabels and
InitialPair. These are inputs to the owner traversal. In particular
Prepared is individual to each side. No equality of saved path data,
capture degrees or signature fields is claimed.

* By Returned.boot and BootFrame.front the common launch evaluates to
  startup. Apply owner_startup to the same frame and use OwnerStartup.primed
  twice. The r1 carry is definitionally independent of ticket. The jump from
  the owner start is ordinary, so use owner_jump directly on f.
* The two calls to Stores.decoded' using the respective picks agree on
  packed position and first coordinate. These identify words 4320 and
  4328. Word 0x18f0 is the common installed target. Both starts retain
  seed words 16 and 24 from the same launch by owner_seed.
* Run metadata_run twice. Ordinary.head depends just on the packed
  position. Ordinary.pad is zero even for different salts. The seed
  words are outside the write set. In each saved record byte 5 is the
  cap byte, because the replacement at byte 6 preserves it. Both sets
  of parameters carry Caps. The exceptional degree at 45 is constant.
  Thus Twin.Cross.Fixed holds.
* Apply deepRows, blocks_price and after_rows on both sides. Down.copied
  gives the same labels at menu clear. Apply seekQuiet and transfer the
  labels by SameLabels.move, the offer by OfferBase.seek and the separate
  openings by Primed.seek. Each prefix costs at most one plus 807293
  hashes and 32853187 + 28099 other steps.
* SearchStart.installed yields two Ready inventories. The packet word
  equals the position word on both sides. Use paired, alike and heads_zero
  as in ComparedSearch.initial, with the modulus from innerAt. This
  gives the InitialPair without using any same-ticket path comparison.

These claims also hold for a common arbitrary incoming target. The
installed case fixes it to the actual carry. They concern initialization
only, before the menu has computed any cached entries.
