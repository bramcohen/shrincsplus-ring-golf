# Output-only signer stages for 2,752

For the output-none event, the next search needs a natural number
target and the final output needs only the fact of issue. Use the
[recorded oracle computation](SignAddressStages2752.md) with
[the machine's path exits](../../src/SignLowerPick.lean). This keeps
the actual non-power-of-two moduli and the actual tip schedule.

From a fixed scan template construct the paid state at 0x13c0 and
use the deterministic decoder. At HT2 include the top path. At HT1
and HT0 install the incoming target at 0x18f0 and the appropriate
cursor at 0x1908. Start just after the preceding reveal. The tree
identifiers are the upper coordinates with the lower coordinates
zeroed. For each tree stop at the path exit, miss handler or reject.
At the three path exits 0x1d68, 0x1f0c and 0x2054,
[Lower.Output.target](../../src/SignLowerPath.lean) gives respectively
the residues modulo 55713, 55563 and 54398.

Record the answers on the run with marked leaf zero. Take the flag and
compression count from that run. Evaluate the selected leaf on the
recorded answers for the target. Query containment suffices for this
last equality and introduces no additional calls. The lower path and
reveal have no HASH. Start the owner at 0x20ac with the actual
coordinates, salt, digest and target, and report a value on successful
halt. This projection makes no claim about the wire bytes.

The stage equations are exact conditional on agreement of the normalized
and live runs, coverage of the selected leaf's queries and valid exits.
In particular rejection or exhaustion is not an ordinary retry. The
bounds for the physical cuts and certification of the image search and
owner continuations are independent obligations.

## Table regions

Use the [packet classifier](../../src/Uniform2752MaskClasses.lean).
At indices 3, 2, 1, 0 take the inverse images of the top, suffix,
branch and leaf addresses under row2752. Higher indices have empty
regions. Applying rank to a common classified address gives equality
of indices, then constructor injectivity gives address agreement.
The common set contains the seed, G, the deep owner cells and additional
loss, mark and group inputs supplied outside rows and message queries.
Tags 2 and 3 classify as framed or other and never as an offer, so they
have no row. Tag 3 is absent from G and the deep packets, whose low byte
must be 231. This proves the required disjointness and message exclusions
independently of the three remaining trace containments.

The [literal check](scripts/SignTargetStages2752.py) reads all 7,964
instruction words from the submitted image. It checks the saved bitmap
arguments, shift and call site at each layer, dispatch to reject or miss,
the divisor loaded into x12 and its store at 0x18f0, the lack of ECALL
words within each reveal strip, and the final jump to 0x69cc. This is
a check of instruction locations. The proofs of run behavior still need
the path invariants.

## Reducing the trace inputs to machine sites

Follow ordinary steps and answered HASH steps of the submitted image,
requiring the source state of each step to precede the stop. This is a
subrelation of the existing visit path. A segment asks only the packets
of valid HASH instructions reachable along these prefixes. Induct on
the remaining steps. A stop, exhausted run, invalid instruction or
failed step makes no query. An ordinary step preserves the obligation
at its successor. At a HASH, append the answered step and use the
hypothesis for the current packet. Mapping the cost changes no queries.
Thus packet membership is needed only at a reachable valid HASH site,
with no bound on the number of sites required in the induction.

## Direct consumer

The flag and carry equations use no table or frame hypothesis. Project
the first component of the tree result for the flag. Project the
selected output for the carry, using the additional equality of the
selected leaf. These give the five equations and the definitional visit
equality separately. For an all-answers query bound, assume the same
predicate on each raw representative run and the owner run at the fixed
place, for every incoming target. Induct on the oracle program to pass
the predicate through the answer recorder. Leaf selection and composition
then preserve it by bind. This applies both to message tags and to the
condition that every classified row address belongs to the current place.

## All-answers site rule

The direct query predicate quantifies over every continuation. A fixed
answer function alone does not cover inconsistent answers at a repeated
address. Keep the ordinary-step relation before the exit, and let a HASH
advance with an arbitrary answer at each call. If the required predicate
holds at all reachable valid HASH sites in this relation, induction on
fuel proves the all-answers predicate. Use this rule on the three
representative lower searches and the owner's segment. The earlier
recorder and composition lemmas then handle the entire visit.

## Judge packets

The four offer handlers use word zero equal to 4096 times the selected
leaf plus 4 plus 256 times the level. The second word is the remaining
packed position shifted by 9, 19, 28 or 37 bits. Therefore the tag is
never 3 and the offer decoder recovers the level, leaf and parent.
At level zero this yields the full position. At levels one through
three the row identifier is respectively b + 1024(c + 512d),
c + 512d and d. These formulas require no condition on either child
label. Check the address by the coordinate bounds 512, 992, 512, 412,
then use the packet equations at a decoded offer state.

## Lower tip packets

Read the low 16 bits of the first header. They are 256 + 4096 times
the lower layer, since each of the three label contributions is shifted
by at least 40. The second request retains the low 40 bits and adds
2048, changing the class from kind 1 to kind 9. For both requests
word one is the tree identifier. Neither tag is a message or an offer,
so classification is entirely determined by those low bits and word
one. The same argument applies to kind 2 for internal nodes. A tree
identifier equal to the corresponding packed prefix gives the same
address as the stage's judge draws.

## Restriction for the direct consumer

A quantifier over every possible answer sequence includes replies that
disagree at repeated requests. Use a query restriction before leaf
selection, permitting a packet only if its first word differs from 3 and
any classified row is the current stage address. Apply the same
restriction at the owner with the full place. It depends only on the
tree address at each stage. Thus the flag and carry equations persist.
Every surviving call satisfies the message-tag requirement and any
classified address is one of the four addresses of the current place.

On deterministic runs, check the condition on the original ordered
calls. When it holds, the restriction preserves each response and the
ordered list of calls. Bind the unchanged stage outputs in order. Only
reached stages need this condition. No change to the submitted program
or assumption about the probability of a blocked call is involved.
Agreement on physical executions still requires proving packet coverage
for those executions.

### Transferring the paid entry

The ordered calls of a selected stage are exactly those of its
representative machine segment. Recording answers adds no query, and
the final projection is pure. Thus the site checks for the three
representatives and the actual owner imply the four range conditions.
In each case the site check concerns a fixed table and only a reached
stage.

At a live entry use the table with the current answer written. Equal
outcomes preserve both the reported first failure and the continuation
at the pair cut. The tariff depends only on the selection and the
history. Consequently transferring the original stage tasks requires
the range conditions only at selected live entries.

### Packet cases

The permission check for a single block separates common packets
(PRF and chains), judge draws, lower tree hashes and owner hashes.
The lower tree number comes from word 1. For the owner use the packed
position from the high 56 bits of word 0 on ring calls, the low 48 bits
of word 1 on owner root calls and all of word 1 on owner merges.
A ring call that has no row still passes. No converse requiring a
ring row for every such call is needed.

The following sites were observed in a local run with retries forced
after each of the four stages, followed by a successful visit. They
identify the instruction locations to check. The list does not prove
reachability or completeness for other runs.

| Calls | HASH program counters (hex) |
|---|---|
| Judge | 2130, 268c, 2c54, 31b0 |
| HT0 | 3ad0, 3b14, 3e88, 407c |
| HT1 | 45a4, 45e4, 4628, 49a0, 4ba8 |
| HT2 | 50a8, 50e8, 512c, 54a4, 5698 |
| Ring | 6b54, 6c04, 6c68, 70a4, 7110 |
| Owner root and merges | 6fbc, 7934, 8118 |

### Concrete interface

[SignTargetGuard2752](../../src/SignTargetGuard2752.lean) instantiates
the restriction with [Asked.restrict](../../src/SignRestrict2752.lean).
In the namespace `Alias29.U2752.Signer.Scan.TargetStages` take
`Guard.S v` and `Guard.visit v`. The six flag fields in order are
`guardCalls.compose v`, `guardCalls.ok3 v`, `guardCalls.ok2 v`,
`guardCalls.ok1 v`, `guardCalls.carry3 v` and `guardCalls.carry2 v`.
The tag fields are `Guard.third v m`, `Guard.second v m`,
`Guard.first v m` and `Guard.owner v m`. Use `Guard.ownRows v` for the
whole attempt. `Guard.same` and `Guard.paid` state the remaining
hypotheses explicitly.

Run `python3 -I -B docs/reduction/scripts/SignTargetFixture2752.py`
from the root to repeat the check with a C++17 compiler. The script
instruments a temporary copy of the public runner and uses its default
public inputs. It records the live query bytes and compares them in
order with the normalized runs. For the three trees it checks both the
representative and selected runs and compares the selected target
after success. It forces the return register to signal a miss on the
first three visits at the selected layer. On the fourth it redirects
the successful owner halt to the retry handler. Visit five ends with
a normal issue. The 14 stage comparisons cover 11,463,641 live packets.
The instruction counts of the instrumented run include replays and
are unsuitable as costs.

### A finite ambient table for replay

Every machine request has index below \(2^{64}\) since the index is
the byte count in x11 divided by 64, minus one in natural numbers.
The dependent sum over these indices of the finite sets of query
payloads is finite. Enlarge the ambient table by its image. This is
an existence argument only and does not enumerate a table for the
implementation.

Put all unclassified non-message cells into the common set. On a
restricted stage the emitted requests are permitted, and every
request comes from the machine run with forbidden replies set to
zero. A classified request belongs to the current row and an
unclassified one belongs to the common set. This proves replay
locality on every table. Any estimates depending on what is fixed
in the common set must use this choice explicitly.

For the painted tape take each finite row to be the filter of the
ambient table by its address. Distinct row numbers give distinct
address ranks. The lock need only include the lifted common set.
Applying the same argument to the owner segment shows that it too
reads only its row and the lock. These are the locality and
disjointness inputs to `Stages.rows_visit` and `Stages.local_owner`.

### First failure and selected targets

For a missed tree use only the program counter of the representative.
The selected target is never consumed on this branch, so there is no
trace inclusion premise for the failed layer. For a passing tree
check the success counter of the representative and inclusion of the
selected calls in its trace. The next target is then the word read
from the selected run. Apply this rule in order, using the resulting
number as input to the next segment. At the owner check either the
retry counter or the successful halt test. This separates the four
first-failure cases and the success case without requiring the
selected leaf to have the same final machine state as its representative.
