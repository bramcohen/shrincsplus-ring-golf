# CERT.3.2.6.C — seed agreement in the stopped stage cylinders

SaltWire.index uses the actual reply at SaltWire.seed.
The keygen coordinates alone need not be assumed to
carry that reply. The installed signing proof
seedSeen_on_live instead supplies visibility on the live
cut: the seed is outside D, appears in the signing
prefix, or appears in the keygen calls. The seed
address itself is fixed by the initial state at fixed
secret key and message. This gives a direct replacement
for hscanQuery_key and hscanAt_local in StageTraceCyl.

Let the reference table g₁ reach the live cut, and let
the other table g₂ agree along its revealed transcript
through N, where N is at least the reference cut time.
On the seed outside D the two extended hashes are zero.
If it occurs in the signing prefix through the cut,
call monotonicity puts it in the reveal through N, so
the replies agree by the transcript. If it occurs in the
keygen calls, the reference key cylinder contains it and
both tables have the same value there. The same proof
also covers a seed that happens to occur in both lists.

The initial states on the two tables agree by
definition. The two trees and marks agree by the fixed
keygen data. For any equal prefix states, scanAt_congr
in both directions now transfers ScanAt witnesses
using the seed equality. This gives the equivalence of
ready predicates used in the first-cut induction at
every earlier fuel, including fuels before the seed
was actually issued. The seed equality was established
once from the longer agreeing prefix, so no causal
claim about earlier execution is needed.

The recovered cut time and live level give the same
cut state. The history fsAt is chosen over seedHash,
which agrees at the seed, so the same ScanAt witnesses
are eligible and the selected history agrees. Finally
unfold SaltWire.index and use seed equality to obtain
the same scan coordinate; return this equality from
the cut replay together with the state data. The HT
fiber proofs and fresh scan-reply slice already run
that replay on the requisite prefix, and can use this
returned equality directly. This requires no identity
of replies outside the stopped prefix and key cylinder.
