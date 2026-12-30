# Issued signatures at one hash and one generated key

## Approach

The agreement hypothesis of completeness_of_lost_key_run concerns
successful outputs. For its signing premise, use Issued.Signing with
a fixed hash throughout. Start the live loop at 0x1238. Keep the mark,
the saved history and any further invariant on the failed places and
memory outside the salt and digest scratch. The initial state and the
hash determine the nonce and every answer. No counter register for the
paid visits or local cycle allowance is needed.

## Estimate

There are two substantive path inputs. The first gives the tree return
and the invariant after setup. The second starts after both history
tests select a place. Every other digest outcome is a skip or a closed
rejection. The 2^25 scans and 26 paid visits are natural indices of
the live loop. Every continuation reduces the first index by one.
Only a paid retry reduces the second.

## Proof

Use the loader to identify the four message words and nonce_index
to rewrite the physical tag-3 request to the query for the salt that
will stamp this visit. Route its actual answer. On a miss use the
instruction proof for increment and branch. A final miss reaches
the shared reject, whose ECALL has a nonzero code. Otherwise Live.more
reestablishes the loop invariant. On a match jump to coordinates and
use Live.history. A blocked place goes through restore_steps and
Live.markedNext or rejects if exhausted. Both skip routes preserve
the extra invariant by pointwise equality outside scratch. A paid
path must either reject, return to the loop with one fewer paid visit,
or reach a successful halt with the issued bytes and both verification
paths for this same answer.

From the initial state follow Entry.start and the tree proof. A zero
return rejects. On success the two counting tables, narrowing, the
seed query at the actual hash and resume establish the first Live
checkpoint. Keep the caller's additional facts there. The resulting
entry and loop give S11. Applying Signing.parsed on an actual successful
output and Verify.accepts with the verifier cycle bound then gives
exactly the agreement hypothesis for completeness.

## Wire and verification

Read the first 92 bits as adjacent fields of 64 and 28 bits and keep
the remaining 21,924 bits unchanged. A stamp replaces only the salt.
On an issued body with the required nonce this is the identity. The
wire law for arbitrary salts requires the replacement even on bodies
with a different salt. Raw parsing is exact. Substituting the two
identities for the read salt and the packed bytes yields the required
verification paths. The acceptance predicate is the pair of paths
before and after the verifier's query on this very salt and message.
