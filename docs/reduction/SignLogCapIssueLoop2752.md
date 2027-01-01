# Capped issuance at the actual scan

## Approach

Use the loop of [CapIssuance](SignLogCapIssuance2752.md) with 15 slots.
Carry the generated-key relation on a chosen tree and mark, the scan
invariant and a nonrejecting path to the exact scan state. At each paid
call keep the digest query checkpoint and the ordinary path from the
actual post-answer state to the paying entry. This specializes the
continuation to a physically reached state.

## Estimate

The skip and selection proof reuses the scan, history and guard lemmas.
There are three finite branches, no new large evaluations and no induction
over the 2²⁵ possible indices. Paid continuation and boot are separate
inputs. Use individual checking of the route and loop.

## Math

Write i = 2²⁵ − (n+1) and j = 15 − (k+1). Live gives both strict
inequalities, so a ready state with either remaining count zero is
impossible. The loader identifies the issued split salt at successor
fuel n with the physical call at i. Concatenate the preparation, hash
and ordinary steps to the nonrejecting path whenever a scan continues.

On no pick, increment once and test the bound at j. On a blocked pick,
restore and test the same bound. In each case an inactive successor
runs the two reject instructions and nonzero halt. An active successor
has the same tree and mark, and absolute index i+1 = 2²⁵ − n.
On an unblocked pick retain the exact history and the selection
equation for this scan. The paid continuation either rejects, returns
to ready at n,k, or issues bytes for this exact salt and digest.
Bind its result into the second and third disjuncts of Issued.Loop.
The boot path and that loop give Issued.Signing. The boot and paid
input statements must be proved on the installed capped image.

## Retry after payment

Reuse the refusal write and the two resume branches. The exit equality
in `SignLogIndexedFailure2752.failure_exact` on the indexed branch only
compares exit tags under added fuel and assumes an active successor.
Issuance needs an actual path also when either guard fails. A closed
segment can include success, so it cannot stand in for a rejection.

Budget one write (at most 13 ordinary steps) and either the final
three slot instructions or four slot instructions plus the 33-step
resume. After writing, use preservation outside the history band for
the counters and carried words. With a slot left use the new counter
and recomputed limit in the guard. On success, append the resulting
steps to the prefix and advance both absolute indices. Otherwise the
guard or slot test reaches the nonzero exit. This uses one case split
per guard and no enumeration of histories. The installed windows
are a separate input until the capped image is in place.

## Recovering the boot path

For any fixed answer function, the state projection of selfRunUntil is
reachable by a nonrejecting path. Induct on the supplied fuel, keeping
the starting state general. A stop, missing instruction, ordinary fault
or non-hash ECALL ends the prefix at its current state. No halt claim
is made in these cases. A valid hash or ordinary instruction prepends
one step to the induction hypothesis. Taking the state projection at
zero remaining fuel in a stopped-prefix equality now suffices. This
costs one structural induction, independent of the boot fuel. The final
state must still satisfy the boot frame or a separate rejection test.

In the boot disjunction the selected branch uses the exact state of
the stopped interpreter at the scan, the same projection as
`TargetStages.startup`. A zero return at 0x1010 instead falls through
the branch and jumps to 0x136c. Check just those two instructions.
To bind a nonrejecting prefix to either continuation, induct on the
prefix and eliminate its impossible rejection constructors. This
also yields a path with the original state remembered at every later
checkpoint. No time bound or termination is inferred from reachability.

## Actual output and verification

Take the buffer at the sign halt. Read bits [0,64) and [64,92) as
the low and high salt fields. If their join equals the winning salt,
rebuilding with the remaining payload reproduces all 22,016 bits by
the split layout identity. The verifier uses exactly these fields,
since its SaltReader concatenates the high slice with the low slice.
Apply the installed reader and the 17 digest preparation instructions
to the rebuilt input, and use the digest postcondition on the actual
answer. There is one small code window and no evaluation over buffers.
This leaves the verifier suffix from the post-digest state. It must
reach a zero-code halt through a nonrejecting path. The suffix can use
the full reader run and the unchanged loader memory.

## Paid return sites

At a selected place require a nonrejecting path to a concrete return
site. There are three possibilities. On code four use the existing
three ordinary steps to the rejection block. On zero, use the four
ordinary steps to the failed-stage site. They preserve all memory and
the stack pointer, so transfer the saved position or bitmap operands,
counters, tables and carried data before applying the retry proof.
On success use the output theorem with the actual buffer. In every
case concatenate paths at the same state. This requires six row
reductions for PC equality and four stage reductions for the saved
operands. It does not establish that an arbitrary paid call returns,
that the tree relation holds for the generated key, or that the
verifier suffix succeeds.

## Converting a successful execution

Recover a nonrejecting path to the exact state of any successful
execution by induction on its instruction fuel. At an ordinary or
valid HASH step, projecting state and exit removes the charge. All
faults and zero fuel contradict success. The only remaining endpoint
is the mode-one ECALL with zero status, at the same state. Apply this
to a winning physical run on the log signer, and use the salt of a
typed pack at address 80. The verifier tail can use the same induction
for its own successful execution. The proof is structural, with no
evaluation of a large instruction count. In particular, an emission
proof about a different signer image cannot supply the physical run.

## First HT3 search

For a run cut at zero residual fuel the execution induction also gives
the exact state when the exit is unfinished. No halt follows in that
case. Run the four setup instructions at 0x1000, invoke
`HT3Builder.signer` on the loaded high secret half, then take this cut
at its first search. The resulting state has the standard HT3 launch
invariant, link 0x1010 and stack 0x18d0. The existing limit increases
by four to 31,226,469 instructions and 89,047,881 cycles at 380,724
compressions. Only the four setup words are checked anew. Later
ordered search, pairing with keygen and scan preparation remain.
