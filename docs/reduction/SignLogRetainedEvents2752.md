# Carrying actual creations through both boot passes

Use BootEvents h r t, with h the oracle of the live segment, and
ExtendsWrites h s t := ∀ r, BootEvents h r s → BootEvents h r t.
The budget, start state and terminal state do not change. At put keep
the existing Creation and add Made h j t u for the request state t and
post-save state u. Its two alternatives are

* j ≥ 412, Fits m, TopHash.modulus t = divisor m, and
  TopHash.Saved t u (h (TopHash.packet (TopHash.tipWords t))) (TopHash.nonce t) 0 m.
* j < 412, the same modulus conditions, the x17 and x18 pointers in
  lists 2j and 2j+1 with equal TopSeek labels, and
  TopHash.Saved t u (h (TopHash.packet (TopHash.pairWords t)))
    (t.getReg .x17) (t.getReg .x18) m.

At batch keep Actual h alongside Batch. At the early root offer keep the
equality of the same two labels on the offered state v. This final
comparison does not insert a record.

## Single insertions

For both tip paths preserve the input identity of TipReady.call before
leaving the helper that establishes the seek PC. The view lemma in that
helper also carries the modulus from the incoming state. Rewrite the
actual saved hash by the input identity. At a pair insertion use
PairReady.call at the start of pair code. The two list memberships and
modulus are already obtained at this cut.

The successful scan reads the other list at offset 32i and advances
x16 to offset 32(i+1). Keep this word equality before passing to a
natural address in draw_at. In the common 64-bit additive group subtract
32 to recover the tested address exactly, even without a bound. x20 is
the drawn pointer. The scan preserves memory, hence the exit state u
satisfies

    TopSeek.label u (u.getReg .x16 - 32) = TopSeek.label u (u.getReg .x20).

The next write changes only frame j + 24. Each tested pointer is at
least 0x9ee00 by the list lower bound, the drawn address and the
predecessor address. A label address equal to the written address would
give equality of the pointer and the frame by cancellation of 24. This
contradicts frame_lt. The branch on x14 orders the two pointers, so in
either order their labels still agree. This proof applies to both
unclipped and clipped scans and the early root. In the first-pass exit
continuation require the equality only at PC 43. The full-list exit
has PC 159, distinct by cancellation of the common code base. Moving
the early root offer to its return site changes just the PC.

## Composition

Fix h throughout the seek, tips and joins inductions. Plain steps carry
ExtendsWrites for any fixed h, composed by application. Each successful
step above gives the strengthened put. The two combine calls use the
Actual trace at exactly their own h. Return the resulting BootEvents in
WalkReturn h r t. Forgetting the new witnesses proves the same inventory
and caller conclusions as before. This supplies execution data at the
walk return. Relating that state to the retained save and transporting
records through later writes are separate obligations.
