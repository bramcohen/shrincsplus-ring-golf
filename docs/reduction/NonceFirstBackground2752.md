# First trials at another reached winner (R.13.4.3)

Work in Installed.ReturnChoice.Source. Fix s : Source V, Bank.book ⊆ D,
DirectGate.Fixed s.menu and s.menu.chainPacket = (UpperWalk.undo s.raw s.hash D).packet hb.
Let reach : s.Reached D w m y.

* Reached.firstBackground takes FirstTrial u w.sk m w.h s.pair a p for arbitrary
  a and p to RingBackground s.raw s.hash u.
* Reached.firstRing also takes right : s.Reached D v n z and
  pos : l.At s v n (issuedKey v n z) z. Specialize a to l.x.a and p to v.place n z.
  Then EligiblePaid s.raw s.hash u and (result l.x .ht0).2.2 = (result u .ht0).2.2.

Replace u.sk and u.h using the first trial laws. The first hash differs from
w.h only at tag 3 in the low word. Equality of this word to 3 would force
the low byte to be 3 by reducing modulo 256, since 256 divides 2^64.
The common leaf predicate already excludes tag 3. Thus the leaf computation
is unchanged by QAll and TopReplay.trueLeaf identifies its common value.
Coefficient requests have byte 1 by request_low. Scheduled cells have byte
0 or 4 by the chain classification and Physical.class_cell. Direct cells
have byte 4 or 0 by definition. Transfer the three corresponding equalities
from reach.fit, TopReplay.scheduled and DirectGate.read.

Apply pos.eligiblePaid to the second reach and use pos.place and the first
trial place to identify the two places. EligiblePaid.acrossBank now applies
with the background just proved and the first trial's TopBank. This gives
the second statement with no equality of keys, messages or trial hashes.
The owner search still has to succeed before concluding ReachedReplay.
