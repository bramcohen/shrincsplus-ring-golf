# Recovering the actual cache witness from a returned offer

The physical receipt and the retained-owner induction use different
existential packages. Match them at the start of the ring, before
choosing either package's first search state. In the A5 namespace prove

```lean
theorem ReturnedOffer.liveHit {x : Paid} {v t : MachineState}
    (out : ReturnedOffer x v t) :
    ∃ a b m, Live.Hit x a b m
```

Save the offer before opening the receipt. Its selected witness gives
a typed successful return at t. Append the dry pack to obtain an
issued endpoint. The receipt's front prefix, its prefix up to v, and
its prefix from v to t therefore give a complete path to that endpoint
from the RingCut state u. Use the same launch and the ready fact of
that RingCut to call firstSeeksWithRows. This front gives ordinary
rows, hence Live.pairedSeeksHit. In the retry case append ownerCut to
the physical path. Together with the new front prefix and its left
search prefix this is a second complete path from u, ending at
0x8ce8. Apply Prefix.finish on both paths with fuel the sum of their
lengths. The final states coincide, contradicting log_not_issued.
The remaining branch supplies Live.Hit. This reasoning needs neither
an equality of existential front packages nor a bound on a global
signing execution.

Each such hit gives an OwnerView and hence Origins.history, tying an
ordinary input row to the retained cache and to a real Front. The
height matches Route.height. Its count equals Physical.owners by the
two threshold tests 960 and 312. Use the word with natural value
256 * Packets.pos p + 231, which fits by Packets.pos_lt, as the cache
header. This gives a Snapshot with tag and History for the offered
key, hash and place. This witness does not assert that the existential
callback state is v.

## Isolating availability from the global scan

For a fixed secret key, finite domain D and place p use the local
observation of q consisting of its values on queries in D permitted
at leaf p. Consider all hashes g with that observation and a successful
actual offer at p. Each supplies a retained snapshot by the previous
argument. Define availability by nonemptiness of this set. Then

```lean
theorem Block.success_of_offered (out : Offered sk q p) :
    (physicalBlock sk D q p).success
```

uses g = q. Two observations agreeing away from a different leaf have
the same set by extensionality, since a permitted query classified at
a leaf has that leaf as its address. Select the witness as a function
of the observation, using a fixed fallback for the empty set.
This isolates the success bit and the raw retained pointers even when
a global scan first succeeds elsewhere. For the stronger conclusion
about the actual selected labels one must also transport the selected
operands, the fill replies, and show coherence across successful
witnesses. Nonemptiness alone does not prove those claims. No statement
here uses LowRun to obtain availability.
