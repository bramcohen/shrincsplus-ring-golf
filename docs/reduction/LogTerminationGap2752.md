# Universal termination for the 26-payment log signer at 2,752

**Conclusion.** Under the first-pass and path correspondence used
in [LogTail](Uniform2754WorkerThreeLogTail2752.md), the signing
part of universal termination fails for the 8,006-word
[SignerLog.sub](../../src/SignLogImage2752.lean), digest
`955d7e95…a025b5`. Just two loops in three upper trees over 23
payments account for at least 70,499,074,358 instructions. This
is a conditional obstruction. The source-level arithmetic checks
below do not include a kernel proof of the machine path.

## 1. Which statement

The last field of [Certificate](../../src/ShrincsGolf/Statements.lean)
is `submission.Termination`. For s = Alias29.U2752.SignerLog.sub
this expands to

    ∀ (h : Hash) (p : Program) (x : Input s.sizes p),
      (evalWithAnswerFn h (s.run p x)).cycles < CYCLE_LIMIT.

Here [CYCLE_LIMIT](../../src/ShrincsGolf/Parameters.lean) is L = 2³⁶
= 68,719,476,736. In particular one needs the displayed inequality
for p = .sign, every sk,m and x = (sk,m). There is no good-key,
honesty, output or probability qualification. Keygen and verification
are the other two cases. [SignLogAdmission](../../src/SignLogAdmission2752.lean)
transports their runs unchanged and proves admission. Its
`sub_cycle_limit` concerns verification.

Let E(n) be the result of evaluating
`Riscv.execute (s.image .sign) n (initialState s .sign x)` at h.
By [execute](../../src/ShrincsGolf/Riscv.lean) and
[run](../../src/ShrincsGolf/Programs.lean), E(L) supplies the
cycles unchanged. The recursion decrements an instruction counter.
Ordinary instructions cost one or four cycles and each valid
one-block HASH costs 130. A final failed fetch is a terminal
failure with no additional charge. Any unfinished run has spent
at least its initial fuel in cycles by
[execute_unfinished_steps_le](../../src/ExecuteUnfinished.lean).
Thus strict termination implies E(L).exit ≠ .unfinished, as in
[not_unfinished](../../src/TerminationNoUnfinished.lean).
The converse would omit the extra cycle prices and strict endpoint.
A failure exit may satisfy termination. Only success gives some
output, so absent output does not distinguish failure from cutoff.

For the separate joint probability argument of
`LogCutoff2752.md`, the path premise needed on good keys can be
stated as follows. Run the isolated searches with their true frame
transitions, including exact restore and retry states, against the
same h. Up to L instructions their concatenation agrees with the
interpreter starting at its actual initial state. In particular if
the reference run issues and its charged instruction upper bound
is **less than L**, then the evaluated signing output is present.
One may include equality when the price covers the final successful
HALT itself. This suffices by splitting off paths of price ≥ L.
It gives no uniform bound on cycles or even on the cost of every
successful reference path.

## 2. What is available on main

Checked at `b008c4ce37`. The following distinctions matter when
looking for a work cap.

* [Assembly](../../src/Assembly2752.lean) requires `MachineEvidence`
  with `slots_fit`, `sign_path` and `sign_room`.
  [SignLoopTermination](../../src/SignLoopTermination.lean)
  proves `Checked.run`, `Checked.terminates` and
  `Checked.not_unfinished`. A plan charges each component as
  entry + scan·fuel + attempt·min(fuel,slots) + finish, with
  total cycles ordinary + 130·blocks. `Checked` still needs the
  image paths and register invariant. `reference_limits` computes
  227,268,934 blocks and 59,467,914,658 cycles for its reference
  plan at 2²⁵ and 26. It supplies no `Checked` for this image.
  The plan's modeled ordinary allowance per attempt, 991,986,495,
  is already below the two-loop debit in §3.
* The 94,561,149-block `cutoff` in
  [Cycles](../../src/Alias29Cycles.lean) is an arithmetic threshold.
  [termination_of_sign_cutoff](../../src/SignRetryLimits.lean)
  asks for an actual per-run compression bound and a residual-cycle
  bound, among its other inputs. It does not insert an early stop.
  A compression bound alone cannot limit the ordinary loop cost.
* On the log image, [Step](../../src/SignLogStep2752.lean) gives
  the digest segment, rejection and a step rule with a paid-path
  hypothesis. [SaltHistory](../../src/SignLogSaltHistory2752.lean)
  gives selection and continuation facts.
  [ToHT2](../../src/SignLogToHT22752.lean) covers the transition
  to the first paid tree. [Join](../../src/SignLogJoin2752.lean)
  handles the retry join under its counter, memory and log premises.
  [LeafBuild](../../src/SignLogLeafBuild2752.lean) bounds the
  builders. The 26 failures and 2²⁵ scans limit iteration counts.
  The offer caps in [RowLimits](../../src/SignLogRowLimits2752.lean)
  concern list prefixes. None of these results bounds the sum of
  machine steps over the paid trees by L.
* [JointTail](../../src/SignLogJointTail2752.lean) takes a pointwise
  `cover` from actual absent output under the good key to model
  give-up. Its weighted estimate cannot establish universal
  termination. The cutoff-inclusive argument uses another split.
* [LogCap](../../src/SignLogCapTermination2752.lean) has
  `Local.run`, `Local.terminates`, `Local.not_unfinished` and
  `termination` for an arbitrary submission **given** the capped
  local segments. The active test is j<15 and i+2²¹j<2²⁵.
  The proved arithmetic is 139,844,304 blocks and 48,837,822,880
  residual cycles, hence 67,017,582,400 cycles. The moving-limit
  [guard](../../src/SignLogCapGuard2752.lean) and
  [helper](../../src/SignLogCapLimit2752.lean) require their code
  and state premises. This is the
  [bounded proposal](Uniform2754WorkerThreeLogCap2752.md), digest
  `eb9d8170…b951ce3`. Its paid and guard hypotheses cannot be
  inferred from the original two-pass 26-payment loop.

## 3. A shorter obstruction using only upper searches

Here is a variant of [LogTail §5](Uniform2754WorkerThreeLogTail2752.md).
It needs no estimate of judge instruction counts, no owner calls,
no second lists and no successful signing HALT. It uses only
positive support. The size of that probability matters separately in
the joint estimate.

Assume the startup, selector, upper block separation, independent
first-list coupling, valid carry and local retry path facts of
LogTail §§1–3 and [Upper inputs](Uniform2754WorkerThreeUpperInputs.md)
with the [enlarged HT0](FSOwnerRedesign2752.md) and actual log.
For the machine implication require prefix agreement through L,
including the absence of a spurious fault or halt before the
specified cuts. No aggregate upper time bound is assumed.

| Search | Modulus b | Cap c | Offers N | Side s | Partner PC | Twin PC | Minimum instructions |
|---|---:|---:|---:|---:|---|---|---:|
| HT2 | 90 | 10988 | 1328199 | 10927 | 4fc8 | 51a4 | 1074539326 |
| HT1 | 78 | 9270 | 1090041 | 9216 | 44c4 | 46a0 | 764365824 |
| HT0 | 124 | 11800 | 1100000 | 11673 | 39f0 | 3b8c | 1226271996 |

For each row, take the potential independent child answers before
conditioning on successful supply. The expected number of eligible
pairs in the s by s square is at most s²(1/b+2⁻¹²⁰). Dividing by
N gives less than 999/1000 in every row, bounding the chance of
at least N there. The shortage and repeat allowance in LogTail §2
including the enlarged shortage is bounded by
1/8192 + 2⁻³³ + 2⁻⁸⁵ < 1/1000. Thus full, distinct lists giving
at least N opportunities, with fewer than N inside that square,
have positive mass. This subtraction precedes any restriction to
successful supply.

Take the good top event, of positive mass by
[LostBound](../../src/Top2752LostBound.lean). At each of 23 payments
restrict to a fresh last coordinate. Every such coordinate has
positive digest mass by [Digest census](../../src/Uniform2752DigestCensus.lean),
and at most 22 of the 412 have been used. Each earlier failure
excludes only an address with a previously used last coordinate.
The three upper blocks are therefore fresh. On the list events
just proved, the independent offer law at each valid target gives
positive mass to HT2 and HT1 issuing at their last opportunity
after ordinary nonhits and to HT0 using its entire allowance on
ordinary nonhits. Use the no-match arm, so there is no refusal
stop. HT0 records a failure. Before visit 23 neither counter
exhausts, even using one scan per payment. Conditional positivity
at each finite extension gives positive mass for the reference
prefix on one table. This argument uses the uncensored reference
prefix to establish support. It does not condition a later payment
on having already fit all earlier payments in L instructions.

Each search must finish the square before its last offer, by
alternating order. Every pair executes the partner bound test,
load, advance and branch. Producing s distinct values on each
side takes at least five instructions per unequal older entry,
even when the low limbs differ. The two loops are disjoint.
Their debit is 4s² + 5s(s−1), giving 3,065,177,146 per payment.
Over 23 payments the total is **70,499,074,358**, exceeding L
by **1,779,597,622**.

Formally one can index a prefix by exact length, with zero at a
cut, addition of k for `Steps im s k c t` and one for a continuing
HASH. Prove by induction that executing precisely that length
from the start yields an unfinished state at the cut. Terminal
steps are excluded. Concatenation adds lengths. An upper-budget
`weaken` such as in [TPrefix](../../src/Uniform2752TracePrefix.lean)
does not prove a lower bound. Track the two loop counters on the
exact derivation. Equivalently truncate it at L. By
[evaluated_execute_split](../../src/EvaluatedExecuteSplit.lean)
a terminal E(L) could not become unfinished with more fuel.
Thus E(L) is unfinished on the above support and the signing
inequality of §1 fails. For this argument the reference trace
need only be related to the physical execution through its first
L steps.

The [check](scripts/LogTerminationGap2752.py) verifies the image
digest, both loop windows at all three sites, the rational support
inequalities and the instruction totals. It does not execute a
whole sign. A kernel contradiction for these bytes would still
need the support and exact prefix lemmas just described. Under
those unchanged path laws a tighter upper estimate cannot close
the certificate. For the distinct capped design the positive
proof route is to establish `LogCap.Local` on its own submission
for every h and x, then combine its termination lemma with the
keygen and verification cases. That route also requires matching
the other certificate fields to the same submission.
