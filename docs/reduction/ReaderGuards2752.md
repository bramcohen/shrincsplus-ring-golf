# Finite payment for the four-family reader at 2,752 bytes

## 1. Statement

At main `32eba7ab9`, use [ReaderMixture](ReaderMixture2752.md)
and the physical comparisons in [ReaderPath](ReaderPath2752.md).
Here is the specialization of
[pay_cases_keep_gk](../../src/Uniform2752PlayerGuards.lean)
and [residual_sum](../../src/Uniform2752PlayerResidual.lean).
It gives, for Q in the reader range, N = Q−6, f = 2^−128,

    E_inst X ≤ ε + E(T+η) + launchDelta ε + 6 N f².

The first theorem sums usable samples only. The second sums the
whole population, including the unusable remainder. Both sums
are divided by the size of the **whole** population. This gives
the seed cost exactly once, keeps the unconditional marker bound
available, and avoids any coupling hypothesis on unusable keys.

In [ReaderPreparation §4](ReaderPreparation2752.md#4-recover-the-joint-draw)
the full law is obtained after summing out the source key.
Our T and η use its original service tape, while X uses its
installed destination. The term 4fu in that note's (3) remains
available for the final scalar estimate in its §5.

## 2. A common exterior

Write H = 2^128. Use [key a s](../../src/Uniform2752PlayerPathReal.lean)
for the low and high halves in Fin H. We need one service pp ω,
tree tt ω and labeling xx ω simultaneously for all H² pairs.
The destination hh ω a s may depend on both. Extend it by the
same default outside the common finite domain.

Start after cancelling the conditioning by the full source key
in ReaderMixture §3. Use the following ordering of the same draw
as [PlayerPath §4.1](Uniform2754WorkerThreePlayerPath.md).

* Prepare the raw and extended coefficients by index, independent
  chain replies, upper atoms, key calls and public key from these
  data. The record definitions range over all eligible witnesses.
  They do not select by the sampled secret. The chosen upper pair
  or its default fixes the public tree input. Equality with the
  actual key is required on retained wins, where All and the
  completed calls give it.
* Prepare deep labels and their full-word lifts, including the
  seed **reply** before placing it. The normalized owner records,
  statuses and selected variables then use the common higher data.
  This fixes the mask and usability. In particular changing either
  half does not switch the branch between the two experiments.
* Use the independent background at candidate seed forms, high
  salt parts, starts, selector and options on the usable branch,
  player coins and fair tape as in ReaderMixture. On the other
  branch use the direct physical message law. The kernels of all
  these choices are independent of the sampled halves at the fixed
  preceding data.

Here is a way to retain the destination in this argument even when
the unused coordinates depend on the secret. For each fixed exterior
e and **each** pair (a,s) draw an independent remaining completion
from its conditional kernel κ(e,a,s). Include all H² completions
in ω. Select only the one at (a,s) to place the original table
and execute the exchange for hh ω a s. For a fixed selected pair
the other factors each sum to one. Thus any expectation of a
single selected outcome is unchanged, including any function of
its destination. This construction needs only finite products,
even when the completion types differ. A kernel includes any
remaining placeholders required for the source. No service
choice may inspect this family of completions.

On a usable exterior take tt to be the padded suffix tree at the
prepared public key and coins, with the B = 3115008 inserted reads
before each sign and no initial four reads. Take pp to be the
specialized service on the last N tape words as in
[ReaderService §§2–3](ReaderService2752.md), and xx the unique
labeling for the empty grant index. Check these fields as functions,
even outside the realized prefix.

* Every salt and coefficient candidate receives its background
  answer. At a deep seed, deepRule returns none unconditionally,
  so the response on a fresh read uses the current tape word.
  The filtering by Gen is in the exchange, outside the response.
  Nonseed operands follow from already prepared labels.
* The owner records and evaluated menu answers depend only on
  normalized data, projections and the history. In the fourth
  family even the true chain packet uses only indexed coefficients,
  earlier chain replies and fixed address data. A hidden live
  operand causes an unconditional skip, never a test of a secret
  placement. Upper records, lifted replies and release decisions
  are common across the halves.
* The openings and message replies follow from the sampled starts,
  selector and options. Payloads use the same merged releases and
  records. The cache, arbitrary-history defaults and halted states
  require no secret. Observer tests and success flags never enter
  the replies.

Consequently the service and its snapshots are fixed across the
pair grid. For **each** pair apply ReaderMixture §5 on its own
completion using exactly these pp, tt and xx. This gives Coupled
for that pair with the same indexed test described below. There
is no claim of a common exchange permutation across pairs or
of a uniform completion conditional on the realized service.

For the player coins take a common finite bound from
[coinBound](../../src/Alias29ColumnCoins.lean) over the finite
inputs to the charged program. Pad unused positions. Coin draws,
the indexed table draws and the conditional draws on nonempty
finite fibres all have rational weights on finite support.
Pick a common positive denominator d for the exterior law including
the extra completions. Replace an atom of mass r/d by r copies.
Call the full copy type Ω₀ and its usable subtype Ω. Then

    |Ω₀| = d,    |Ω| = (1−ε)d,    Z = Ω₀ × Fin H × Fin H,
    W = |Z| = d H².

Both halves remain unrestricted in Ω. In particular no copy has
been retained or discarded on the basis of a win.

## 3. Specialize the guarded sum on Ω

Use n=N and constant pg = machinePrograms images2752. Besides the
fields of §2 take the following arguments of pay_cases_keep_gk.

| Argument | Value at the selected sample |
|---|---|
| w | Constant rational one on every run state |
| Keep | Honest success for every message **and** a counted win on hh with the actual coins |
| InputEvent i | DeepEvent or OtherEvent for all four families at i |
| FirstInactiveIssue, HigherUnavailable | I, False |
| InactiveVerify, UpperFail | False, I ∨ L |
| InputEv, OutputHit | False, η = 1 |
| P, xs, y | [point2752](../../src/Uniform2752FinalPPoint2752.lean), empty list, answer zero |

Here I and L have the guarded definitions of
[PlayerResidual §2](PlayerResidual2752.md). The variable η is the
union of the core signal with suffix marks. The types allow the
entire retained test in Keep. This avoids reconstructing a win
from a terminal state without access to the table. The bounds on
w are immediate. The indicator of Keep is precisely X′, with no
weight on a discarded sample.

For InputEvent use the suffix indices of
[CoupledGate](../../src/Uniform2752CoupledGate.lean) on the
pre-exchange T and the actual synchronized suffix. Each hit
occurs at an uncached ask. The recorded family has no hit.
Quarter and deep hits contribute to D₀, a middle hit contributes
to M, and the upper family hit contributes to A. Thus the
indicator of the existential indexed event is ≤ D₀+M+A. Genuine
seed forms are handled by IGen. If the chosen implementation
includes additional tested hits, [coupled_widen](../../src/Uniform2752PlayerGuards.lean)
allows enlargement provided the same count bound is retained.

For split, assume Keep, absence of IGen and absence of indexed
hits. A differing sign comes with equality at its command.
The synchronized history identifies the preceding commands
because each live step prepends an entry. By ReaderPath §2,
an earliest inactive issuing visit gives I. Otherwise the actual
active visit has the same opening and bytes on the merged grant,
so cannot differ. This gives SignSplitKG without any assumption
that output marks are absent.

For [DescentK](../../src/Uniform2752PlayerPathKeepG.lean) one
additionally has agreement through every prefix. If I or L occurs
use UpperFail. If η=1 use OutputHit. In the remaining case apply
the verification and core argument of ReaderPath §2 on this
retained win. The physical digest event uses the **actual** list
and submitted reply. With no marks the signed case contradicts
freshness and the other case gives a signal, contradicting η=0.
This closes that case by contradiction. Thus the last disjunct
of DescentK is never needed. Its supplied list can be empty on
every sample, and event_nil makes the separate digest event in
the theorem's conclusion false everywhere. In particular there
is no unguarded payment for a digest event on an arbitrary run.

Write R = residualR I L. With J the number of uncached forms
in the N suffix snapshots, the theorem now gives

    Σ_(Ω,a,s) X′ ≤ Σ_(Ω,a,s) (ind R + D₀ + M + A + η)
                  + H Σ_Ω J.

The final term uses [First](../../src/Uniform2752PlayerPathPolicy.lean)
and the candidate lists of [PlayerPathPay](../../src/Uniform2752PlayerPathPay.lean).
An ask at 255 is not a form. Extend J and the right-hand charges
by zero off usability. Dividing by W, observe that

    H Σ_Ω J / W = f H² Σ_Ω J / W = f E J.

This identifies the seed allocation without counting S again.
The first theorem already paid for IGen. Add at most ε for X′
on the omitted draws to obtain

    E_inst X ≤ ε + E(ind R + D₀ + M + A + η) + f E J.            (1)

## 4. Specialize the residual sum on Z

On the **full** Z use the following fields of residual_sum.

* I and L are false off usability. Kc is the count of projected
  places of ReaderPath §4, with its actual value even off
  usability. Existence of a projected witness refers to support
  in the original draw. It does not fix any of the unselected
  completions of §2. Replication by positive integer weights
  preserves that support under projection.
* star is starCount with the usability guard. It counts every
  suffix ask at integer 255 including repeats. mid is middleCount
  with the same guard, record and hidden-variable test as the
  second family of ReaderMixture §4. Its decode and Hit coincide
  with those selected by gateAt by disjointness. Hence star = D⋆
  and mid = M. They are zero off usability and require no
  particular service there.

The three hypotheses follow from the launch projection, marker
count and linked bound in ReaderPath §4. Explicitly multiply those
estimates by W to get

    Σ ind I ≤ W/2^1500 + C f Σ Kc,
    C Σ Kc ≤ Σ star + C Σ mid + B·2^40 ε W,
    Σ ind L ≤ W · 6 N f²,

where C=119808. The second line uses at most 26 markers per
sign even on the unusable remainder. The first uses the full
conditional law on each deleted block. Restricting that law to
usable outcomes could change the repeat probability.

Apply residual_sum and divide by W. With the same R as in (1)
this gives

    E ind R ≤ f E D⋆ + C f E M + launchDelta ε + 6 N f².

In (1) replace the residual by this bound. Use ReaderPath §3
for E D₀, E A and (1+C f) E M. Together with f E J and f E D⋆
their total is at most E T by its pointwise policy budget.
The result is §1. This is a specialization of existing Lean
implications on paper. The joint draw, execution witnesses,
aggregate estimates and terminal argument remain physical inputs.
