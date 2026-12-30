# Exclusion using only the relevant tickets

AuditR9aOwner_2752 §4 asks whether every picked ticket admits a winning
order. A ReadyOrder specifies an ordered callback witness with zero
initial pad, no skipped winning veto and a particular budget. We do
not deduce that witness from an arbitrary successful visit. For example
in an abstract scan with one vetoed hit followed by an accepted hit,
the order listing both callbacks violates the no-veto clause on its
first element. This example concerns that list only.

There is a weaker exact interface. For each retained v keep one picked
ticket with a successful visit. For each index i require transfer of
owner presence from such a witness to (salt i, word i) only when
pick mark (word i) = some v. The upper results are independent of the
ticket. Thus a successful witness implies success of the indexed visit
at v in this case, by compose_eval and the three successful flags.

## Local replay for a fixed failed index

Let p be the pick at i. Choose a function τ from places to tickets.
At p it is exactly the ticket of i. At other retained places choose
the successful witness. At all remaining places its value is unused and
can be the ticket of i. Define a local AddressStages by keeping the
three tree stages and returning the original owner at τ(v) for every
input ticket at v. Its Regions are unchanged. Owner holds by reflexivity
because the entire local program is ticket independent at fixed v.
At every retained v the local visit succeeds by the preceding paragraph.
Where v differs from p this needs only the witness, with no transfer.
At p the local visit agrees exactly with the tested one. Apply Replay.plan
for this single exclusion, then discard the local program.

This constructs planOfIndexed with the original failed field by definition,
including all indices and both the original word and salt. No universal
winning order, fallback digest, unused salt or extra success is needed.
One can specialize to indices actually paid by including an index
predicate in failed and requiring transfer only on that predicate.
The unrestricted version uses the constant true predicate.

## Machine quantifier

For the stronger presence comparison, arbitrary salts are bounded members
of Salt. OwnerStartup.primed and legal_owner require only the pick.
The chosen row, ring captures and saved marks can vary with the digest.
R9aRanges and R9aMenu preserve bounds separately. The selected callback
compares position, target and root labels, not these saved values.
Thus the expected statement on every picked digest is transfer of
presence, with one actual success at the retained place. The traversal
induction proving the transfer is a separate obligation.
