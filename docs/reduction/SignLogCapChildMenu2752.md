# Owner menu on the capped signer

This supplies the execution argument for the tip case of
[ChildInsert](SignLogCapChildInsert2752.md). It concerns the 2,752-byte signer.

## Approach

Keep the state before the root packet and the result of each individual
chain. Strengthen the derivation of `OwnerMenu.run` at its internal cuts.
Its published conclusion forgets the number of ordinary instructions
and excludes the active cache from its memory guarantee. Those facts
cannot be recovered by projecting that conclusion.

Use `OwnerMenu.Entry s p f a n`, with the installed position, two degree
bytes, source rows, pair table and cache invariant below. Fix the hash
function throughout. The output should give the same `OwnerMenu.Result`
as before, a prefix on `SignerLog.image` with `ownerStop`, both certified
halves at the state u with PC 0x6f60, and the cache invariant on return.
The entry needs the installed values but does not require empty flags.
The tip's successful list equation and freshness are separate hypotheses
for identifying the stored record and ruling out a duplicate. Carry
`s.getReg .x26 = 0` separately from the caller's zero-twins invariant
when applying `tipStored`. A scan miss preserves x26. The entry
conditions alone allow a nonzero incoming value.

## Estimate

All 239 words from 0x6da8 through 0x7160 and all 25 words at each
of 0x789c, 0x8080 and 0x88e4 agree between the images. Neither stop
address, 0x136c or 0x8ce8, occurs in these windows. The worst case
has six chain calls, each of 243 instructions. It fits with 294
instructions to spare in the menu allowance of 2000.

## Execution and cost

Count ordinary instructions and HASH instructions individually.
The following counts are independent of cycle charges.

| Part | Instructions |
| --- | ---: |
| Entry from 0x6da8 | 22 |
| Side lookup and link write | 12 |
| Half miss setup | 9 |
| Quarter lookup including its pointer write and flag test | 1 + 8 + 2 |
| Extra on a quarter miss | 1 + 14 + 243 |
| Half chain setup and call on a half miss | 11 + 243 |
| Side increment and branch | 4 |
| Root packet, HASH, reduction and return | 23 + 1 + 26 |

At a half hit the branch at 0x6e2c goes to 0x6f50. On a miss take
two quarter lookups. The branches at 0x6e7c and 0x6ee4 skip their
respective save and call blocks on hits. The three call sites
0x6eb8, 0x6f20 and 0x6f4c return at the following word. At 0x6f5c
the first side goes to 0x6e00 and the second falls through to u.

For a chain, the pair setup, HASH and reduction take 31 + 1 + 12.
The jump at 0x70d4 goes to 0x713c. Each of seven unary rounds from
0x70d8 takes 14 + 1 + 10 before the degree check. Each of the eight
checks uses two branches and exactly one check executes three mark
stores, since d lies between 0 and 7. The last five instructions start
at 0x7150. The sum is 44 + 7·25 + 8·2 + 3 + 5 = 243.

Thus a side costs at most 12 + 9 + 2·(11 + 15 + 243) + 11 + 243 + 4
= 817. The menu uses at most 22 + 2·817 + 50 = 1706. Outside that
interval, `OwnerTip.prepare` uses 7 instructions and `OwnerTip.finish`
uses at most 7n + 9 by `cost_bound`. Together these give at most
7n + 1722 from the tip stub to its dispatch destination. In the
potential accounting, charge the 7n to older slots, 16 to completion,
and 1706 to the tip. The bound 2000 applies to the menu itself.

## Transport to the installed image

Use the cuts in the table, retaining the concrete ordinary runs from
`SignMenuCachedLinks`, `SignMenuMiss2752`, `MenuChainHash2752`,
`MenuChainRun2752` and `SignMenuCachedRoot` before existentially hiding
their costs. For each straight run start with its first PC. If r words
remain, all r source PCs are in the common window. Peel one step,
substitute the shared fetch, and apply `Prefix.ordinary` since the
source PC differs from both stop addresses. For r greater than one
the decoded instruction advances by four. Split at each control word
so a branch, jump or return can occur only in the last step of such a
run. Its target is supplied by the corresponding run's postcondition.
This avoids assuming that an arbitrary indirect return stays in the
window. The three HASH sites 0x6fbc, 0x70a4 and 0x7110 use
`Prefix.hash` on the same arguments and answer, with the existing
mode and validity proofs. Concatenate by `Prefix.trans`.

Apply the same argument to the seven-word tip stub ending at its
indirect call, then resume at p+28 after the menu returns. For the
suffix follow the induction in `OwnerTip.scan` at word 10. The
empty test reaches word 21. For a nonempty prefix, split the probe at
each comparison, take the match path through words 15–18 or the
advance at 19–20 and invoke the induction hypothesis on one fewer
record. The exit from 21 takes three or four instructions, splitting
at 23. No assertion about a stop at the final destination is needed.
This proves the prefix for the same witnesses used to establish the
ordinary register and memory conclusions.

## Cache and packet

Freeze the entry rows, position, degree bytes and table. A quarter key
is (owner, side, quarter index, nonce). Its value is the chain of the
two corresponding rows. The pair index k enters `quarterValue` only
via the nonce, so all k yielding that nonce give the same value.
A half key is (owner, side, k). Its value is the chain of its two
quarter outputs in order. These are precisely the `chain`,
`quarterValue` and `halfValue` in `SignLogCapChildChains2752`.

For each nonzero flag require the two triples at offsets 0 and 24 to
equal the chain output and selected mark. At +48 for a quarter require
the **low 32 bits** to equal the nonce. The store does not need to
clear the upper half. For a half require the two 32-bit fields at
+48 and +52 to hold the quarter addresses and both quarters to be
live. Zero initial flags suffice. Slot numbers 0–19 and 20–69 are
disjoint and the stride between owners is 128 slots. Within each
kind, division by 5 or 25 recovers the higher indices, with the
remainder giving the nonce or k.

At each side, the first link store targets the new tip record outside
the cache. On a half miss, each quarter pointer write targets a
different half-word of the still cold half. Use the 32-bit replacement
equation to preserve the other half-word. For a quarter hit its
certificate supplies the triple. For a miss the nonce store targets
the cold quarter. The subsequent chain receives the two frozen rows
and preserves the nonce word. Its Done fields establish the new
certificate. No other live slot changes, because its eight words
are outside both the packet and the 64-byte destination. In particular
the first quarter survives the second lookup. The half chain then
receives these two certified triples and preserves the packed links.
The same reasoning preserves the first side through the second.
On any hit all stores into the hit slot are skipped. The scratch
saves and packet stores stay outside the cache and the frozen sources.

Consequently at u the two selected pointers, calculated from the
entry table, name certified halves. The loaded position is unchanged.
Applying `tip_eq` identifies the exact root answer after decoding,
including the two high bits in header positions 40 and 41. The
reduction, return and tip suffix write only the packet area, destination,
possible twin marks and END, all outside the cache. Under the stated
successful list equation, old-record equations and Nodup, `tipStored`
rules out any old twin mark by comparing both limbs. This completes
the induction for the next menu invocation.

## Check

Run `python3 -I -B docs/reduction/scripts/SignLogCapChildMenu2752.py`.
The check compares the four code windows, validates the direct
control targets and recomputes the path counts. It does not execute
the signer or certify the initial installation.

## Keeping the existing chain witnesses

The pair and unary run theorems already return counted paths. To
transport these without opening their private reductions, use a lower
bound R(p) on the number of instructions to leave the chain. Set R to
zero outside the word range 0x7028 through 0x7160. Inside, use the
following values, with PC differences divided by four as natural numbers.

| Source PC p | R(p) |
| --- | --- |
| 0x7028 through 0x70d4 | 7 + (0x70d8 − p)/4 |
| 0x70d8 through 0x7138 | 7 + (0x713c − p)/4 |
| 0x713c | 7 |
| 0x7140 through 0x7160 | (0x7164 − p)/4 |

Only the source words matter. Every step at a positive rank has
R(source) ≤ 1 + R(target). Straight instructions and HASH advance by
four. The jump at 0x70d4 lands on rank 7. From 0x713c the two ranks
are 9 and 6. From 0x714c they are 5 and 32. The indirect return has
rank one, so its target is unrestricted. Check this inequality against
the decoded instructions, including both possible branch targets.

For any counted path of length k at most the starting rank, induction
gives the installed prefix and R(start) ≤ k + R(end). In a concatenation
the first inequality at the intermediate state supplies the remaining
budget. Ordinary runs use step induction. The initial 44 steps start
at rank 51, the 25 unary steps at rank 32, the two or five degree
instructions at rank 7, and the five exit instructions at rank 5.
Use this lemma separately at each cut in the degree induction. Do
not apply the rank test to the complete 243-step path.
