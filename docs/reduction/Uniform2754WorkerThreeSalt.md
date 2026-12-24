# Paying for public reads of the signing salt address

**Result, 24 December.** In an independent replay with m distinct
low halves in public salt addresses, the exact probability of a
first match is `m/2^128`. Count verifier reads. This is a statement
about the path before a win filter. The matching event need not
cause the two replies to differ. The relevant service hypothesis
is in §2.

The published reference driver has `oth = pure false`. Neither that bit nor
a digest signal detects the match. There is nevertheless space on
precisely these slots. On the *same* metered experiment one can add
`2^-128` per public salt address to the left side of `Family.pays`,
leaving its right side unchanged (§§4–5). No new exceptional debit
is necessary **if the public prefixes are linked** (§6). In
particular a separate payment of the bound `(Q−2)/2^128` is
unnecessary under this hypothesis. The link to the installed law
is a real condition on this route. **Section 8 gives a second
route**. Put a fresh low half only in the physical record. This
pays public hits there without having to identify the installed
and metered counts. It permits a larger keep and leaves a credit
for repeated labels. Neither extension changes the statement of
`fromProjection` in [Projection §5](Uniform2754WorkerThreeProjection.md).

I use the reference definitions at
`63b993cc7d94999003015902f9c563049838c1c2`. As in
[Projection](Uniform2754WorkerThreeProjection.md), `D/X` stands for
`Uniform2754TransportBottomDriverX.lean`, `O/X` for `D/OuterX`
and `F/X` for `Uniform2754FinalX.lean`. Also write `I/X` for
`Uniform2754ImagesKeptX.lean`, `A/X` for `Alias29ColumnX.lean`.
The typed fees in [the project skeleton](../SKELETON.md) give the salt
row `(f,0)`. This note supplies the counting and payment arguments
for the specific address, oracle and stopped meter.

## 1. Which queries can match?

Write `N = 2^128`, `f = 1/N`, `n = Q−2`, with `Q ≥ 3` and
`n ≤ 2^127`. A query is salt-shaped when it is one block, word 0
is exactly 2 and word 7 is zero. Number the eight 64-bit words
starting at zero. For such a query u put

    p(u) = word 1 + 2^64 · word 2.

For any fixed high key half h there is exactly one pair (p,m)
such that `u = secretAt (h·N+p) m`, given by p(u) and the message
formed from words 3 through 6 in increasing significance. There
is no pair for other u.

Proof. `A/SaltAddress` 14–25 takes the startup query of the signing
state. `Alias29StartSalt.lean` 10–18 gives the one-block words

    2, mem[0], mem[8], mem[48], mem[56], mem[64], mem[72], 0.

The state writes the 32 key bytes from address zero and the 32
message bytes from address 48, in little endian order. The latter
four aligned writes touch none of the key words. The two retained
key words are `sk mod 2^64` and `⌊sk/2^64⌋ mod 2^64`. Their
weighted sum is `sk mod N` by Euclidean division. The analogous
four-word reconstruction recovers m. Substitution of those two
values reproduces the block word for word, proving the converse.
This uses the input layout and `query_word`. The source drafts
`A/SaltLow` and `A/SaltLowHidden` are marked UNTESTED at this
revision. The calculation here is on paper. `secretInj` alone
fixes the key and would give only message uniqueness.

In particular `frame u = none` by `A/SaltAddress.secretFrame`.
Also `Outside (addr u)`. For a one-block query `addr` has residue
2 modulo `2^64`. Neither kind of packet in `D/LiveTimed.Outside`
has this residue. Reduce them modulo 256, as in the proof of
`tag_outside` there for residue 3. Use
`Uniform2754CallsAddress.lean` 24–25, 74–77. Ring has byte 231 and Root has
byte 0. No selected target, input probe or output mark is needed
for a salt-shaped query. This disjointness is about the meter.
An oracle read can still return a real word to the player.

## 2. A path independent of p

Use the installed experiment of [Projection §5](Uniform2754WorkerThreeProjection.md).
Expose these variables, before imposing any win or exclusion test.

1. Choose a uniform high half h. Keep a separate uniform low half
   p unexposed. The key is `h·N+p`. Equivalently replace the low
   half of the uniform original key by a fresh p using
   `A/HiddenSeed.replaceLow` and `A/HiddenRefresh.freshKey`.
2. Draw the original word table x on `F/Run21.runDomain` and the
   fresh full 256-bit word V(m) for every message at the placement
   of `F/Positions21`. Use one V(m) for **all** invocations on m.
   Sample the packet redraw R by `F/Canonical21.canonicalTrial`
   69–72, preserving its actual law. The placement depends on p
   but the vector V and R may be drawn independently of p.
3. Put `K = install h D cover R x` on the domain D. Extend by
   `Contest.extend D ∅` as in `F/RawTrial21.liveTrial`. The actual
   extended oracle Kₚ agrees with K except at the addresses
   `secretAt (h·N+p) m`, where it has value V(m). Indeed they all
   belong to D, are distinct for fixed key, and coefficient writes
   miss every such address by `F/Messages21.noOverlap` and
   `installedMessage` 55–69. The coefficient seed is
   `seed128 sk = ⌊sk/N⌋`, so K is independent of p.
4. Use common independent tapes for the remaining randomness of
   `F/Game21.after`. Draw them even on branches whose actual trial
   will return early. A finite random program can equivalently
   be sampled with a random choice at every possible random node.
   Equal prefixes then take equal random choices.

On the detached path use K for every public read. Use V(m) directly
for the signer's initial private query on m, retaining the cost of
the call. Keep all other code and response conventions. In
particular take `start V(m)` exactly as in `I/Program.sign` 44–47,
including on repetitions and failed signing attempts. Do not
stop this path on a hidden match. Drop `excluded` for now. It can
only prune a real run. The same applies to a filter on the output.
For usability specifically, `A/FamilyCut.cutPrivate` and
`F/Positions21.preserved` allow the fixed failure label to be kept
through a low replacement and a salt refresh when used with their
stated layout. It is the label **before** coefficient installation.

**Service assumption.** For fixed high half, x, R and starts, the
keygen output and each signer response on Kₚ must agree with the
ones on the detached service using K, for every p and input. Only
the public outputs, including failures, are needed here. There is
no p argument in the player or the public checker. A sufficient
way to prove this assumption is to factor the private programs,
apart from their designated start access, through the high half
and oracle answers off the salt addresses.

For the reference `F/Run21.candidateRun` this reduces to the
following checks.

* `I/Cache.prep` maps `initial` over `Retain.cached sk`. In
  `Alias29RetainFull.lean` 14–16 and `Alias29RetainWalk.lean`
  13–16, the only key argument in the walk is through
  `topOps.coeff`, which uses `seed128` (`Alias29TreeField.lean`
  40–43). Neither `savedNode` nor `searchTop` takes the key.
  The cached result is unchanged by varying replies at tag 2.
  Here is the footprint argument. The coefficient queries have
  PRF tag 1 modulo 4096. Each saved chain and fold uses the
  field and circuit queries of the top leaf. Leaf completion
  uses the leaf circuit and, if enabled, its repeat. Their
  tags modulo 4096 lie in {0, 256, 2304, 1} by
  `A/FamilyHt.available` and its query lemmas. At every search node the only
  new query is a `wireHN` circuit query, again off 2. Apply this
  argument inductively to the two subtrees and the search
  iterations on their answers. At each bind the first result
  agrees, so one compares the same continuation. This also keeps
  the saved words. In particular any cached value computed by these
  operations agrees whenever the two input oracles agree off tag 2.
* The other queries of `I/Program.run` have message tag 3.
  `I/Machine.enter` computes the branch from the public scan
  word and common state, then possibly uses the attempt. By
  `I/Cache.service` 34–43 it suffices to check `z.key` and
  `z.localRun` on equal top, digest and place along these paths.
  The loop then agrees by induction through skip, retry, issue
  and exhaustion. This also explains why the shared vector V
  is essential.
* On the public side, `A/Contest.interact` and `checkForgery`
  56–66 pass the actual keygen output and the same log and
  candidate bytes to `I/Program.verify`. Its first digest read
  is framed. Record **all** further public reads, including
  `z.check`. They need no footprint restriction.
* `I/Lazy.LocalMatches` 106–112 controls calls and the retry
  projection. It places no such restriction on public key
  bytes or the issued signature payload. Thus the abstract
  `Service` type and `LocalMatches` alone do not discharge the two
  program checks. For any proposed service, both programs and
  their query footprints still need to be identified. Include key
  generation, signing, every intermediate stage, and opening from
  the log.

## 3. Count at the first public match

Use a slot for a public hash query, including on a cache hit, or
for an invocation of signing. Label the latter as signing, never
as a public read of its internal address. Count attempts even on
failure and repeated input. Use no slot for a random choice.
Continue through verification. Stop after n slots, or earlier on
completion. The public path can use the cap on signing calls in
`D/UnderCap`. On a contested win, signing calls are within
lifetime. Every sign uses at least one hash by its startup and
every public hash consumes a unit by `A/Contest.count`. Under
the key floor of at least three calls, these slots fit in n with
room for the terminal state. These are precisely the lower bounds
in `O/ServiceFinish.Passed` 36–41. If the floor is available only
on the wins under consideration, use the cap even on the other
paths. Equivalently intersect the estimate below with those wins.
No claim is made about arbitrarily long losing runs.

Fix all draws of §2 except p. Along the detached path collect the
set D* of the values p(u) for salt-shaped public reads u, and let
M count these reads with multiplicity. For the actual path run
without the rejection filters and with the same cap, write Hit
for a public query equal to `secretAt sk m` for *some* m.
Under the service assumption,

    Hit  ↔  p ∈ D*,      Prₚ[Hit] = |D*| f ≤ M f ≤ n f ≤ 1/2.       (1)

Proof. Up to the first such query, common coins, keygen, signer
responses and all earlier public answers agree. Induct on the
recorded actions, using the known equality of the public
transcript to identify the next action. At each public read the
query itself is now fixed before looking at its reply. By §1 it
matches exactly when it is salt-shaped and its label equals p.
Consequently the first matching indices agree, including absence
of a match. If it is present, the two replies at this index can
be equal. Neither equality nor disagreement there affects the
argument. After it there is no comparison of suffixes. Average
over the still uniform p. This proves (1).

A payment just for the first occurrence of each distinct p(u)
also works. Charging every such read allows a local proof with no
extra state below. The inequality for the mass of *usable winning*
runs with a hit follows by intersection, before taking the
expectation. Dividing by the probability of winning would give
a different assertion. In particular (1) is not a bound of f on
the posterior probability of each new label after previous misses.
The elementary count is on the independent path, with no test of
its labels against p.

## 4. Where the meter pays

`Alias29External.lean` 34–43 gives an expectation bound on a
Boolean draw `oth`. It does not specify a coupling to a real
query. In the actual family `O/MeterFamily` 33–42 requires
`oth = pure false`. Moreover `A/Signal.signal` 17–18 asks for a
dishonest covered digest. A lone salt read has no such implication.
On an empty history take a single salt-shaped public ask, then
stop. The matching p has positive prior mass, and this action is
an unframed step with silent state transition. The empty initial
digest state remains unseen. Thus neither literal containment test
is the right proof of payment.

Here is a strengthening of the stopped inequality. It is local to
the payoff. Keep the game, driver, positions, state transitions,
mark, line, and schedule fixed. For an optional snapshot s put
`j(s) = 1` if the raw command in s is a salt-shaped ask, and
zero for everything else, including missing snapshots and signing.
Add `f j(s)` to `Meter.fee s` throughout the payoff, writing a plus
superscript for the resulting auxiliary quantities. Write `J` for
the sum of j over the n snapshots of a path. Thus for that path

    finalPay⁺ = finalPay + f J.

The indicator for the union of past, mark and `seenMain` remains
a **single** indicator, even after the first mark. In particular
this statement does not approximate a Boolean charge by a sum of
Boolean charges.

Fix the digest list C in the stopped argument. Set

    c = (2^59+131)/(131·2^179),       c/f = 256/131 + 2^−51,
    x = price game C,                f ≤ c ≤ x ≤ 1,
    r = 1−(x−f),                     0 ≤ r ≤ 1.

Use `floorQ = f` in `A/Stopped.cost` 12, `Alt131.c` 104 and `rates`. The guard line
`1/(135·2^121)+f+2^−184 ≤ c` in `Alt131.guard` is a separate
guard computation. It is unnecessary on a salt slot. In the real
notation of `D/LiveReserve` 38–46 the reserve for l remaining
positions and the bit s for `past ∨ seenMain` is

    B(l,s) = l f + 1−r^l + s r^l.

This is R(N,D) in [Trace (11)](Uniform2754WorkerThreeTrace.md)
with N=l and [D]=s. At x=c, l=n and s=0 it is B(n) in
[Threshold §6](Uniform2754WorkerThreeThreshold.md). It satisfies

    B(l+1,s) − B(l,s) = f + (1−s) r^l (x−f) ≥ f.                 (2)

**Induction.** Claim `O/MeterMove.Bounded` 78–81 with
`pathAvg⁺` in place of `pathAvg`, under the same quiet hypothesis.
This holds for every allowed history and timed channel.

* The path concatenation in `O/MeterBase.final_front` 74–91
  splits the extra sum into head and tail. The exposure identity
  98–109 adds just `f j(head)` at the head. All distributions and
  successor channels are unchanged.
* In `O/MeterBound.bounded` 111–132, zero length, done and a sign
  without lifetime have empty prefix. Their j terms vanish.
  A live sign and a framed ask have j zero. Keep the two
  `by_digest` estimates with the stronger tail hypothesis.
* For an unframed ask off the salt shape, keep `other_bound` and
  `fresh_move` with that tail hypothesis. For a salt-shaped ask,
  §1 and `O/MeterBase.free_step,no_event` give old fee zero and
  no mark, for every current word. Use `other_bound` 70–86 through
  `expose` and `Stopped.silent`. For each draw the state is unchanged,
  and `winNext` has truth value `past`. The continuation may still
  vary with the reply, including a cached reply. In every case
  `tail_timed` allows the induction bound `B(l,s)`. Its average
  plus f fits by (2). This replaces the call to `fresh_move` on
  just this branch. Bounding the new fee by the old probe ceiling
  here would be unjustified.

This proves the claim without any conditional probability bound on
a hidden label. It allows continued payment after a mark. At the
empty starting state s is zero, so the resulting stopped bound is
the original `allowance x n`.

## 5. The same payment on the physical table

Fix a `Family`, its probability law ξ, permitted lifetime L and
window row w as in `O/MeterFamilyCost.pays`. Draw e from ξ, r₀
and H from the family's salt and digest tables, W uniformly from
`Table` and d from the fair length-n tape. Use their exact
conditional laws in `O/MeterFamily.audit`. With v the selected
network `a.x e W`, take

    z  = v.observed Q (a.game e) r₀ H,
    tt = v.cells (a.game e) r₀ H,
    J  = ∑_{i<n} [snapshot z tt W d i has a salt-shaped ask],
    S  = E[f J].

These snapshots are defined without a choice of L or w. In
particular the *same* S is available for every row comparison.
The strengthened conclusion is

    a.audit.amount ξ + S ≤ (Outer.coins ξ Q).ev (line … L w)
                            + a.actual ξ.                         (3)

Here is the transfer, since merely inserting a fee into the
original `invoice` inequality need not preserve it.

1. In `O/MeterPosted` 41–60 add the sum to `reward.fee` using
   `revised`. Keep `reward.hit`. The same indexed equality of
   prefixes proves `active_eq⁺`, including on missing entries.
   Thus `fixed_pay⁺` follows from §4 just as in lines 64–82.
   The change of law in `D/Visible` 41–62 is for arbitrary
   `Reader.Reward`. Its `readout` and `active` both evaluate the
   fee after clearing `otherBad`. Use the same change of law and
   averaging in `posted_pay`. In `D/Visible.output_point` the
   fee occurs on both sides and cancels, including on signal.
   The upper `Reader.posted` is unchanged.
2. On the concrete execution `O/MeterEvaluation.eval_at` 42–49
   identifies each evaluated entry with the observation of the
   indicated snapshot and some release labels. An ask survives
   observation, a done command gives no ask, and j ignores the
   labels. Hence the added fee is exactly `f J`. The old
   `tick_pay` and `tick_mark` still compare precisely the old
   price and the same mark. Add the common fee to both sides of
   `O/MeterReader.to_reader`. This proves an invoice for
   `bill + f J` against the **augmented** reader. The premium
   remains `[tag ∨ alive ≠ 1]`.
3. Average that invoice over d in `O/MeterEngine.billable` and
   `O/MeterPayable.payable`. In `O/MeterQuote.reader_bound`
   use the corresponding `posted_total⁺` from step 1. Its upper
   `perTape` is unchanged. For `O/MeterLines.line_cost` 52–72
   the main amount is now `due + E_d[f J]`, nonnegative, with
   this augmented invoice. The proof uses the same `mean_swap`,
   safety, salt law, distribution and quiet fields. Thus

       E[due] + S ≤ E[line].

4. By `O/MeterSavings.lower_cost`, averaged as in
   `O/MeterFamilyCost.pays` 35–41, the original
   `a.audit.amount ξ ≤ E[due] + a.actual ξ`. Add S and use step
   3. This proves (3). No change is made to `SignalEvents`, the
   original side fee, the answer table, the
   mask or the accepted classes.

## 6. Which public reads can draw on S?

Here is a precise comparison criterion. It also permits discarding
paths paid by a different event. Let λ be the law of the draws in
§2 other than p. For each draw x' mark some public slots on its
detached path. Count only the first occurrence of each distinct
salt label, retaining a slot if a usable winning run assigned to
this payment can have its **first** salt match there. One can
decide this by substituting the prospective label as p. Keeping
extra first occurrences only weakens the estimate. Write d(x')
for the resulting count. By (1) the assigned probability is at
most `f E_λ[d]`. This use of an indicator at the one possible p
is valid even if other tests after the match depend on p.

Let ν be the full usable physical law of [Projection §5](Uniform2754WorkerThreeProjection.md)
with the fair tape adjoined. Equivalently draw the original key
and on its usable part take the family's law of §5, using
`O/PhysicalKept.book` and `outerLaw`. Write `S̄ = ∫ f J dν`.
It suffices that

    E_λ[d] ≤ ∫ J dν.                                               (4)

One way to prove (4) is an allocation of the measure on marked
source slots to physical salt slots. Each marked (x',i) has mass
λ(x'). On the right each salt-shaped (y,j) has capacity ν(y).
Split the source masses as necessary, keeping incoming mass
within capacity at each right slot. Summing gives (4). In
particular, under a coupling that keeps the public prefix through
the query on all relevant paths, send i to the same position of
the paired path, provided the paired marginal on each position
is dominated by ν. Equality of suffixes is unnecessary. One can
stop the matching at a prior event already paid in its own
account. That event must actually pay the discarded runs.

Two distinctions matter here.

* Matching the first read *only on the hidden-hit sample* gives
  source weight `f λ(x')`. Matching that weight to the unscaled
  right slots and then multiplying by f would use the low-half
  probability twice. Match slot visits before that factor or
  prove (4) directly.
* A conditional mask law and the full physical law can give
  different expectations of J. A count in the former cannot be
  used as a count in the latter without an inequality. For an
  argument using the sampled law of Projection §7 directly,
  the reserve proof applies on the actual comparison channel
  under its required independence and timing conditions. The
  salt fee is the input fee on those positions. It is included
  once. There is no further term for finding a secret address,
  and (3) for the full law need not be invoked on a restricted
  conditional distribution.

## 7. The usable mass test with this credit

Here is one application with the same physical family as in
Projection. Keep its G and use an admissible execution realizing
the maximum A. For each usable key k write `aₖ` for the audit
amount, `bₖ` for the signed actual side and `Sₖ` for S from §5.
Then

    E[1_usable aₖ] = A,      E[1_usable Sₖ] = S̄,      bₖ ≤ n/2^272.

For the first equality, `O/PhysicalKept.expected_charge` (58–60)
expresses the conditional audit amount as the bill on `winsAt`.
Apply `O/PhysicalSample.exact_billed` (45–50) with
`O/Wired.supply_eq` (49). Its nonnegativity premise holds because
`O/PhysicalRetained.keptReward` (49) is the indicator of win and
keep. For the maximal keep of Projection §4 this indicator is G
on every table. The five averages are precisely the inner
averages of ρ. The second equality follows by adjoining the fair
tape in ν. For the inequality use `O/PhysicalKept.side_fit` (78–90)
with other function and bound both zero. Its conditional
expectation test is then zero, and its pointwise fee test holds
with equality. In `O/PhysicalKeptExecution.supply` (66–72) the
fee is `surcharge`, which on a usable key is exactly `directDebit`
by `O/PhysicalExecution` (51–53).

A version of the global argument sufficient for this application asks

    Lwin ≤ A + S̄ + 17 n/2^256,                                      (5)

where Lwin is L of Projection §5, the usable installed win mass.
For example (5) follows if the salt-assigned part satisfies (4)
and all remaining usable wins have mass at most `A+17 n/2^256`.
Those remaining wins and (4) for a concrete dispatch are open.
In (5) and (7), the term `17n/2^256` uses the staged part of
`C = 17n/2^256 + 4n/2^272` in [Paid (8)](Uniform2754WorkerThreePaid.md).
The side inequality below spends at most `n/2^272` from the
remaining part. Both charges belong to one allowance.

Proof of sufficiency. Replace the usable value of `globalPay` by

    [aₖ + Sₖ − bₖ]₊.

Keep the unusable value unchanged. By (3) this is at most the
old nonnegative line for every permitted L and w. By the side
inequality, `aₖ+Sₖ` is at most this new value plus `n/2^272`.
Add the unusable trial once and average (5). The excess is bounded
by `n(17/2^256+1/2^272)`, which fits `n·perAction`
by `F/Outer` 16. This is just
signed subtraction before the positive part. Replacing the side
by its absolute value would be invalid.

In the series version of
[`F/Global21`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/054e2cfc392b5acf1cb58f149f7151c1f6db6732/src/Uniform2754FinalGlobal21.lean#L49)
(49–55, 96–117), use the same substitution in the strong and
rare cases. Apply (3) in place of `Family.pays` with the augmented
amount, leaving the two game identifications, the row comparison,
the driver and all later costs unchanged. This is an extension
of the comparison on paper. The projection test of Projection §5
still requires its original stage bound. Its minimum charge is
unchanged.

## 8. Give the physical record its own independent low half

One can avoid (4) by changing the physical comparison. Introduce
an independent coordinate in the physical law and change the
fee. We calculate the resulting eligibility test on **full W** and
the credit for repeated labels. In this application no hit-assigned
mass is removed from Lwin by (4).

**Construction.** For any original k and chosen finite exterior
E with its law, replace E by `E × Private` with product law,
where `Private` is uniform on the N low halves. Denote the extra
draw by u. Pull back the basis and dispatch by the first
projection. The failure label of k is unchanged. The basis,
dispatch, game, salts, fibre law, digest distribution, W, d,
mask, selected network and its public responses are all independent
of u conditional on k and the original e. In particular the
dispatch may still depend on the *original* k. This independence
is by construction and is required even for the response at a
matching address. Never change the comparison path on detecting
a match.

In `O/PhysicalRetained.Retained` 34–48 choose its secret with low
half u. Its high half can be a function of the fixed retained
inputs. The secret is fixed before the table. The retained oracle
may depend on u and W. In particular it can install the true salt
words on the honest side. The secret and oracle help define the
award and its proof. They do not enter the detached network's
response. For simulated table T and fair tape d let

    B(T,d) = [the simulated log at T,d has an ask of
              secretAt sk m for some m],
    fee(T,d) = surcharge(T,d) + B(T,d).

Compute B from the selected network at T through all n positions.
The network is constant on a chunk by dispatch uniformity, used
also in `O/PhysicalRetained.keptRecord`. Thus this is a function
of the comparison inputs T,d at the fixed exterior. In particular
it is independent of the choice of coupled W in the universal
comparison. It need not be known before running the tape. At
fixed original k,e, fibre, starts, digest table, T and d, the log
is fixed across u. Write D for its number of distinct salt labels.
By §1,

    E_u B(T,d) = f D,               D ≤ J.                         (6)

Here the honest signer, if any, need not have been run. No
hypothesis about the behavior of `z.localRun` is used in (6).
It is a count on the simulated path only.

**Enlarged retention.** Use the two fields `valid` and `compare`
of `O/PhysicalKeptExecution.Execution`, adding `B(T,d)=0` to the
antecedent of `compare`. These modified fields suffice to build a
`Retained`. The new fee is nonnegative. If it is below one, B is
zero and the old surcharge is below one, hence `clear` by
`O/PhysicalKeptExecution.supply` 78–89. This is the direction
needed here. There is no need to identify every clear row with
a subunit debit.

Apply [Projection §§2–4](Uniform2754WorkerThreeProjection.md)
with eligibility now meaning *alarm false, clear, no B*. Indeed B
is determined by the simulated log and the fixed secret, so the
transport to the self companion and the converse keep its truth
value. All inside-read, cache and recognition arguments are
unchanged. This gives the largest award G⁺ for the modified
fields. It contains the original G at the same secret and oracle.
The following sufficient test avoids any continuation search.

* On a valid physical win take the honest prefix through the first
  fixed mismatch j, **including the command there**. When no such
  j exists take the entire honest log. If this prefix has a public
  salt match then G⁺ holds.
* Indeed, an outside violation must follow that prefix up to the
  command j. Its reply at j can differ, but the query has already
  been made. Every violating simulation therefore has B. When j
  is absent, any certified simulation has the complete honest
  log, again with B. Neither case leaves an eligible violation.
  A match only on the honest suffix after a different first
  mismatch would not suffice.

**Price.** At a usable key let a⁺, b⁺ denote the audit amount
and signed side of the book built from this `Retained`. Let β
be the full mean of B at that key. The book has the same
driver and upper line, now averaged over identical copies.
By (6), `β = f E[D] ≤ Sₖ`. Moreover

    b⁺ ≤ n/2^272 + β.

To see this use `O/MeterFamilyCost.no_increase` on the whole
nonnegative fee. The mean fee splits linearly into the old
surcharge mean and β. Bound the **surcharge alone** by
`O/PhysicalKept.expected_fee` and the `ready_rows` argument of
`side_fit` 78–90 with other zero. The same surcharge is obtained,
for instance, by using a dummy original execution with keep
always false on every copy. This bound does not require the
mean of B conditional on u to be small. One must not apply a
uniform-in-input bound for B at that step.

Apply (3) to this book. Its usable payment `[a⁺ + Sₖ − b⁺]₊`
is at most the old line and satisfies

    a⁺ + f E[J−D] ≤ [a⁺ + Sₖ − b⁺]₊ + n/2^272.

Consequently, writing A⁺ for the usable mean of a⁺, an alternative
sufficient comparison is

    Lwin ≤ A⁺ + ∫ f (J−D) dν + 17 n/2^256.                        (7)

Use the product exterior for ν. This time only repeated low
labels still give an unused credit. Adding all of S̄ to A⁺
would charge the same slots twice. Equally, one can drop the
nonnegative repeat credit. Formula (7) follows by the same
global payment argument as §7 on the new book, without treating
it as a supply of the old `Execution`. The data are full-law
data throughout. No conditional law on a proper mask class was
substituted for the product marginal.

Thus payment of the public salt discrepancy can be localized
on the physical side. The remaining substantive requirement is a
lower estimate on A⁺ for actual lawful data. Low replacement
in the installed experiment preserves its original marginal by
§2. That fact alone does not couple it to these records. In
particular the keygen value, answer consistency, honest replay
of non-salt reads and signing, and the remaining protected
recognition and terminal tests still have to be handled.

## 9. Referee checks

Check word order and the full header, the same V on repeated
messages, the independence of the *unfiltered* path, and the
inclusion of the checker in the cap. Verify that j vanishes on
every non-ask and that a salt ask leaves the state and mark
unchanged even if its answer changes the continuation. In (3)
compare the added sums on the same positions and check that S is
independent of the row and lifetime. In (4) check the factor f
on both sides. Finally check the signed subtraction and the use
of usable mass in (5). For (7), verify that the extra draw u
is absent from the dispatch, that B is tested on T,d, and that
the new fee is averaged over u before applying (6).

Run `python3 -IB scripts/Uniform2754WorkerThreeSalt.py` for the
[exact checks](scripts/Uniform2754WorkerThreeSalt.py). These test 56 reserve states,
9,604 abstract path examples, 1,063 signed ledgers, 19,440 prefix
comparisons and 3,196 ledgers with the extra fee. These
check the identities and boundary cases, including equal replies
at a match and suffixes that differ. They do not model or certify
a physical dispatch.

The path programs have four steps. The calculations do not
establish (3) on the service, its transfer through the reader,
(4) for a real comparison, (6) on a physical product or (5)
and (7) for installed mass. The
[negative checks](scripts/Uniform2754WorkerThreeRejections.py)
are separate. Run
`python3 -IB scripts/Uniform2754WorkerThreeRejections.py` with the
three sibling scripts. After verifying the source and output
hashes the driver makes twelve independent edits to this
example in memory. All twelve trigger assertions.
