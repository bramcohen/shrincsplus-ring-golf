# Issuance from the actual fixed segments

## Approach

Use the fixed-hash row certificates from SignLogCapRows2752
without repeating any failure or retry reasoning. Unlike an
exit tag, FixedSegment retains a path at every constructor.
Its closed case can still succeed. Recover the precise stopped
state in that case. Restrict the successful output obligation
to a payment with no reachable next cut. Otherwise a later
successful retry could be mistaken for this payment.

## Estimate

Two structural inductions on derivations, using the hash at
the actual request. No decidable test on the image, no loop
over the fuel, no list of visits. The row cost or number of
visited instructions does not affect proof checking. This
removes the need for a separate return witness for all failed
visits. It leaves salt, writer and verification for successes.

## Math for the proof

Fix h. A closed Segment either proves a rejecting path or
reaches a successful halt by a nonrejecting prefix. Induct on
the segment. Its next case has false postcondition. Fetch and
ordinary faults reject. At an ECALL which cannot execute HASH,
mode one and status zero give exactly Halt. Otherwise mode one
implies nonzero status, so the stop rejects. Compose ordinary
steps directly. For an arbitrary-answer HASH instantiate the
continuation at h applied to the actual hash input. Weakening
does not change the path. Repeat for FixedSegment, admitting
also an endpoint satisfying its given postcondition. Keep
the nonrejecting prefix to this endpoint, including in the
successful closed case.

Consequently a fixed segment can be used at any new postcondition
if each reached old endpoint supplies a continuation, and so
does each reached successful halt under the additional condition
that no old endpoint is reachable. Indeed if an old endpoint
is reachable, compose that prefix immediately. If none is
reachable, apply the preceding induction. In either case the
resulting path may reject. An entirely rejecting path can
be bound to any new postcondition by eliminating false.

For a payment use Rows.exact_cost on the actual Pay obtained
from ScanAt, selectPhys and Paying. Its postcondition is Cut
at the two incremented absolute counters. If Ready holds,
append the reached prefix to the path through this scan and
use the same tree and mark. The live bounds give
2^25 − (n+1) + 1 = 2^25 − n and 15 − (k+1) + 1 = 15 − k.
If instead the new guards are closed use rejectPath at 0x136c.
On a successful halt with no reachable next cut, require only
that the actual buffer has this scan's salt and satisfies the
verifier suffix at this digest. Apply the output lemma. The
restriction is essential: it is local to the actual paying
state and includes neither the scan prefix nor a hypothetical
alternative oracle.

For the boot fixed segment it suffices that a reached successful
halt implies a reachable initial Ready state for the same tree
and mark. Thus the no-ready halt case is impossible. Combine
the two applications using the singleton tree relation and
the existing signing lemma. The generated key is needed only
in the successful payment obligation. Keep this implication
separate from the fixed segment cost certificate.

## Linking to key generation

Split on the same root search used in key generation. On a miss use the
empty tree relation and the reached failure state. On a hit use the
singleton relation of the returned tree and its mark. Substitute the key
by pair_key and apply paid_rows at that very relation. This needs one
case split and no enumeration. The frame proof only requires the boot
step count plus 33 to fit CYCLE_LIMIT, independently of the estimate
used to discharge that inequality.

## Using the measured top search

Use the observed heap walk on failure and the returned boot frame on
success. This adds one map cancellation, one prefix composition and
a numerical comparison of 7300652159 with the cycle limit. Neither
branch requires a second search or the older, smaller price.

If the search returns none, the map of scanFull.pair over fullPass
returns none, so fullPass returned none. The status field then yields
x10 equal to zero. Compose the seek and walk prefixes and prepend the
four setup instructions as in top_miss. On success common_price and
returned_of_price yield a particular returned tree. Project its boot
frame and span, then use ready_of_frame. For that same tree specialize
the counted supplies and decoded owner to each pair of scan counters.
Pay.rows_with_decode gives exactly the rows used above. The output
condition is only needed under that tree relation.

## Recovering the verifier suffix from execution

A successful concrete verification and the correct digest suffice.
First prove the converse to the success part of path soundness for a
fixed image and oracle. Induct on fuel. Zero fuel, missing fetch,
ordinary fault and failing ECALL are impossible. A successful stop
gives the three halt fields, and a HASH or ordinary step prepends its
actual transition to the induction path. Charging preserves exit.

Next remove a known ordinary prefix by induction on Steps, peeling
one instruction of fuel per step. Zero remaining fuel cannot succeed
before a step. At the query remove one more instruction using the
actual answer, and apply the converse at the resulting state. This
costs two structural inductions independent of the cycle limit and
requires no estimate of remaining fuel. Instantiate the prefix with
the salt reader and digest setup. Its query is exactly the message
and parsed salt. The response equation then rewrites the resulting
state to VerifyDigest.after, providing Suffix for every allowed
reader run from the given input.

## The first field of the packed signature

Read salt directly from the emitted signature at its actual profile.
Wire.pack_salt identifies its value with field zero. Equality with
the value of the live nonce gives salt equality by injectivity of
the residue representative. This costs one packed-salt projection
and one use of the preceding suffix result, independent of the profile
and of the other fields. Thus for the returned bytes it suffices to
exhibit the packed fields, field zero, and successful verification of
that encoding under the generated key. No uniqueness of decoding or
injectivity of the hash is required.
