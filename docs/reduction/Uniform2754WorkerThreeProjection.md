# Which installed wins can project to a retained execution?

**Paper result for the reference interface, 24 December.** At fixed
physical data we can eliminate the alternative tables from the
retention test and compute the least charge in the projection
argument of §5, called `fromProjection` here. On a valid
winning row with correct exterior replies there is just **one honest
log** to check. If a reply is wrong there is one first disagreement
and a test on legal continuations from it. Neither test averages over
a comparison tape. Sections 5 and 6 give the joint law, the exact
missing inequality and an obstruction to using a mask-conditioned
law as the projection. No installed bound or new
price is claimed. The calculations concern the published reference
interface. Applying them to the 2,752 candidate requires its own
program and distribution checks.

**Sources.** Use the reference definitions at
`63b993cc7d94999003015902f9c563049838c1c2`. In this note `D/X` stands
for `Uniform2754TransportBottomDriverX.lean`, `O/X` for `D/OuterX`
and `F/X` for `Uniform2754FinalX.lean`. The fixed version matters.
`O/MeterActual` 39–44 requires consistency at every budget on
selected-region queries of seen places. This condition only
checks those queries. `O/ServiceFinish` 36–41 uses
`MenuConsistent` as well. The physical draw in §5 includes the
entire table. The decision to keep a win can depend on that table
even when only part of it is visible.

## 1. Fix the physical game

Fix service Z, opponent, `3 ≤ Q ≤ 2^127+2` and `n = Q−2`.
Choose E, its laws, bases and dispatches. For every fixed
`i = (k,e,r,b,H)` choose a secret and an oracle function on tables.
These are the two data fields before choosing keep in
`O/PhysicalKeptExecution` 51–65. In particular the secret cannot be
selected after seeing W. Write

    x = plan (dispatch k) (e,b)
    z = x.applyAt W
    g = ((basis k e).scene (fail k)).game
    c = z.observed Q g r H
    ss = z.cells g r H
    h = oracle W.

Use the actual `x.wins sk oracle W` and `z.Valid sk oracle W`. A win
can be retained only if it is valid. In the rest of §§1–4 assume
both. Use `c.tree` with the capped player, the fixed player tape and
the network public key. Write P for the n-step honest play with
oracle h and the genuine sign evaluation at sk. Keep complete logs,
including cached reads, failed issues and the verifier. On termination
pad by the unchanged done state, without appending events.

By `Network.uncapped` and `D/Terminal.terminal` this play has ended
in true by n with exactly the reverse log in `Delivered`. The proof
uses the keygen value, its call floor, the positive signing costs
and the actual call count in the definition of win. The hypothetical
play `played` in `O/ServiceReplay` has this same session at every
step. Its first projection steps by `honest` independently of the
comparison service. An active session at index j has exactly j
recorded events. Any two plays with the same active session at j
have the same earlier event sequence. The program and its
continuations are deterministic, so they have the same earlier
sessions too. The same argument applies to two equal completed
logs by removing the padding. See `D/Service` 43–68.

## 2. A test on W

A *legal simulation* starts at `(c.tree, [])` and uses the following
rules for n actions. It uses W as the local table throughout.

1. Copy the cached answer at a repeat. On a fresh outside read use
   `c.fallback.read es q`. On a sign use
   `(response c ss W 0).sign es m`, with 0 the all-zero tape.
   Both are determined by the current history. Append the actual
   reply, including a failure. Pad done as in §1.
2. On a fresh inside read use `portion.privateRead` for the active
   row at `locate q`. If `slot c ss W q = some l`, put W(l) in
   this tape position. Otherwise any word can be put there.
   This specifies the argument of `resolver`. A recognized read
   uses its stored value regardless of this argument. Keep the
   ordinary resolution and cache rules. No hypothetical answer
   enters a prior choice.

Use the predicates `inside` and `slot` of `O/ServiceActive` 91–102
and `O/ServiceSlots` 45–61. A slot implies inside, and `one q`
recovers its address. In particular no outside or cached action
needs a word. `O/ServicePanel` 46–78 gives the position and the
private read. `O/ServiceSchedule.before_sign` proves the sign rule.

**Every honest inside step is legal.** At a fresh inside read take
the word `(h q).toFin`. The selected-region consistency at budget Q
identifies this with W(l) when there is a slot. Here
`Network.seen_same` identifies the actual active set. If the
resolver finds no recognized output it returns that word. Otherwise
apply the recognized branch of `O/ServiceAnswered.answered` with the
two tables equal. The public grant set is forward, a recognized
output has all its chosen coordinates visible, and the saved label
and physical extra reconstruct W at the matching address. Local
consistency gives h(q). This branch uses neither a no-guess
hypothesis nor agreement on a different region. It also follows by
expanding `D/Resolver` and `D/Recognize.recognized_iff`.

Call a simulated log **eligible** if the alarm is false and `clear`
is true, exactly the two antecedents in `compare`. Section 3 explains
how to evaluate both from the log. On P, let j be the first active
step where the fixed reply in rule 1 differs from the honest reply.
Cache hits agree on an honest prefix. The only possible j is a fresh
outside read or a sign.

* If j exists, declare a defect E if the honest prefix of length j,
  **followed by the rule 1 reply**, has any eligible legal
  continuation to n. Test the whole continuation, including its
  alarm and its visited messages.
* If j is absent, P itself is legal. Declare a defect C if P is
  eligible and passes the following recognition test. At every
  active place and for every occurrence in P of a selected-region
  read with a protected hit, there must exist a time `a < n` and
  an output o pinned to itself that is recognized at that address
  using the row's public grants from the first a events. Compute
  the test with W's menus, setup and original labels. This is the
  quantifier in `D/Authentic.Produced`, including the strict bound
  on a. It allows a recognition **after** the read. It does not
  add the state at time n. Repeated occurrences can share a witness.

In either case take the inapplicable defect to be false. The
assertion is

    a valid win at (i,W) is retainable  ⇔  ¬E ∧ ¬C.                (1)

This is a finite test. It need not be cheap. In particular, replacing
an existential continuation by a typical continuation would change E.

## 3. Remove the alternative tables

### Paths

The sets of simulated n-step logs in the two descriptions below
are identical.

* Run over all representatives R, masks M, T and tapes d in
  `compare`, keeping only the chunk and `Coupled c ss T d W`
  requirements for now.
* Run the legal simulations of §2 on W.

For the forward inclusion `O/MeterDispatch.uniform` gives the same
network z at T, W and the chosen representative with its mask.
`O/ServiceCopied.Coupled.preserved` yields `kept c ss T W n`.
By `O/ServiceLocality.local_equiv` the two panels agree at every
place for the same tape. Hence the simulated services coincide.
`O/ServiceOpen.assignment_same` gives the same assignment on
every tape. At every assigned position its key l therefore satisfies
`d j = W l` by `Coupled.copied`. By `O/ServicePeek.askAt` and
`O/ServiceOpen` 59–63 the assignment is precisely the fresh
query's slot. This gives rule 2 and proves the inclusion.

Conversely, take T = R = W and `M = x.status W W`. W lies in its
own chunk. Fill the tape chronologically, writing the chosen word
at that position and zero when no word is needed. A prompt at j
depends only on earlier answers, a private read at that prompt
uses position j and no other, and a sign does not depend on d.
This gives the stipulated path, including every cached read.
`Coupled.fixed` is reflexive. Every assigned word is W at the
assigned address, hence `Coupled.copied`. This proves the reverse
inclusion, without choosing an entire independent tape that happens
to reproduce a desired log.

### Eligibility is fixed by the log

The eligibility test uses the *simulated* log. To compute `clear`,
form the visited set by inserting the message of each frame ask
and each sign using the first n prompts. Include a repeated frame
ask, even on a cache hit. Use the same combined fibre words,
starts, failure data and search trials in `O/PhysicalExecution`
54–58. To compute `tag`, replay the projected prompt kinds under
the same digest configuration, r and H from the empty core with
the actual cap `2^40` and the n-step limit, then test `signal g`.
Keep the digest calls and signs in their original order, including
the answer returned by the opening for that sign. These operations
need no hidden row answer beyond the simulated log.

Here are the two identifications. `O/PhysicalDispatch.actor`
changes the direct driver at T into the plugged one. The underlying
unplugged network is also constant on the chunk, since
`seen_unchanged` preserves the mask. `O/MeterEngine.driver` uses
`Meter.player`, which projects the channel with the constant
label field of `gauge`. No rate, fee or private mark enters the
driver. See `O/MeterPhysical` 46–47 and `O/MeterPosted` 46.
The three branches of `D/Trace.project` give other, digest and
sign. In `O/Visited.visited` the digest continuation receives the
H entry and the signing continuation the opening for that m.
Induction on the visited recursion now gives the set above.
In the alarm the same projected player is evaluated by `erun`.
`D/Projection.projects` identifies that run with tracking the
prompts, starting at the empty invariant. Stop the tracking at
the actual cap, even if a longer log was supplied. At each step,
`O/MeterIssue.wired` and `O/MeterRoute.aligned_at` give the
next public response, using the cache when present. Thus both
recursions follow the simulated log for as long as they run.
This argument compares paths, without asserting equality of the
players on counterfactual branches. In particular switching T
to W or refilling unused tape positions leaves eligibility on the
given log unchanged.

### Recognition is fixed by the log and W

Consider a log equal to the completed honest session. At each
active place the local returned session agrees with it by
`O/ServiceClear.recreate`, at every index through n. For the
release set use `D/Retained.released` on the installed local
service. This gives `publicSet` of the local grant on that prefix.
The grant of `suppliedService` is the source grant, unchanged
by the other panels or tape. Thus the remaining issue in moving
`Faithful` from T to W is equality of these grants, the targets
and the recognition predicates. Panel equality on one input
alone would not imply all three.

Fix p. First replace T by `patch T W p`. If p is inactive its
patch equals T by `O/ServicePatch.patch_idle`. At an active p
use `patch_safe` and the argument of `O/ServiceKeep.kept_data`
62–85, retaining the full conclusion of `D/Replay.replay_data`
42–51. It gives the same cursor, evidence, `MatchSlots` and
original labels. In detail the replacement agrees off the vacant
sites, so `untouched` puts it in the history part at the original
labels. The same nonlocal values put it in the surroundings.
`MatchSlots.loss` fixes the excluded sets. This proves equality
of all arguments to `Spec.src`, so the grants agree. Now replace
the patch by W. The two tables agree at p and off all local keys.
`patch_actual` transports the run, `O/ServiceNormalized.menus_same`
gives equal menus, and the original labels agree by `same_original`,
as in `O/ServiceLocality` 56–75. The nonlocal evidence agrees as
well. No successful cursor is lost or gained. This also follows
from the mask equality and uniqueness of the successful cursor.

For clarity, let a and a′ be the matched menus in the first
replacement, with setups u and u′ and common original labels v.
For the same public grants the two visible views y coincide.
`D/Resolver.available_eq` and `D/PlanEq.recognized_same` identify
recognition at every output and address. The pin functions agree
by `MatchSlots.sel` and the selected indices in `Accepted.q,h`.
The target at each address is unchanged. Indeed `D/Target.target`
selects a place using the layout alone and returns the saved
label at a pin. Every pinned nonce, quarter, pair and positive
half degree is a chosen output by `Uniform2754TransportQueueSiteWire`
102–108. Its saved label is the corresponding component of v by
`saved_chosen`. At half degree zero use `MatchSlots.leaf` with
the selected pair, which is examined. This last case cannot be
read from v. The resulting equality of targets transports
`protectedHit`, including equality of the submitted label.

It follows that, when the log agrees through acceptance, the
`Returned` clauses already hold and every `Faithful` clause
is equivalent to the test in C. The pinned-output requirement
and the time range are exactly those in `Produced`. The forward
direction reads each witness from the reproduced local walk.
For the reverse use the same p, time and pinned output on that
walk. The same proof covers every successful local realization
in `O/ServiceFinish.Certified` 67–70.

## 4. Proof of (1)

Suppose j exists. Any simulated log with a violated
`OutsideOK` clause has the same active prefix as P immediately
before the offending step. The earlier sessions therefore match
by §1. The offending step must be j, since a fixed unequal reply
earlier would remain in that log. The clause is violated exactly
on taking the rule 1 reply there. Section 3 now makes E equivalent
to the existence of an eligible companion violating `OutsideOK`.
A completed log matching P is impossible. In particular it cannot
be `Delivered`.

If j is absent then all `OutsideOK` implications hold for every
companion. For an eligible companion to be `Certified` it must
have P as its completed session. By §3 this requires C. Conversely,
if C holds, walk P, choosing the honest word at each fresh inside
read as in §2. Section 3 realizes it on the self companion W,
gives eligibility and proves `Certified`. This supplies an actual
violating witness. These alternatives exhaust `compare`.

Take keep on winning inputs to mean `Valid ∧ ¬E ∧ ¬C`, setting
it false on nonwins. The previous paragraphs prove both fields
of `Execution`, on **all** inputs, including those off support.
If one wants, one can instead set keep false at an unsupported
outer input without changing the mean. Every admissible execution
with the same secret and oracle can retain at most these wins.
This is the largest award for those data. It need not have
positive mass.

## 5. The joint law and its exact price

Keep the same data. Work with nonnegative real probabilities and
embed nonnegative amounts in ℝ≥0∞ at the mean interface. The full
physical draw has modest notation even though its sets are large.
Use `κ = original (runDomain Z opponent)` and the actual
`f = fixedFailures Z opponent`. Write U for usability. Define

    L = Eκ Pr[U(k) ∧ InstallGame.wins Q | refreshedTrial k].
    ρ = κ(dk) [U(k)] ξk(de) salts(k,e)(dr) uniformTable(dW)
                           SF(k,e)(db) ST(k,e)(dH).
    G = Win ∧ Valid ∧ ¬E ∧ ¬C,      A = ρ(G).

Here `salts` takes the original scene of the chosen basis at e.
`SF` and `ST` take its encoded decoder. See `O/Fib` 55, `O/Wired`
45–49 and the order of the five inner averages in
`O/PhysicalSample.exact_billed` 45–50. The table has the uniform
counting law before testing keep. The formula determines a
subprobability ρ, with no exchanges of dependent kernels.
The installed wins on unusable keys are paid separately. Neither
L nor A includes that part.

**Projection test.** Here are the exact hypotheses meant by
`fromProjection`. Draw a key k and trial t on the installed side.
After seeing k and the trial result (a Boolean and a count), draw
an auxiliary finite variable. On this joint space choose a map
to physical points, a carry flag and a nonnegative charge. The map
is active when carry holds and the image key is usable. A held
point is a physical win whose keep flag is true.

* `Projects` requires the active image measure to be at most ρ.
  Equivalently, test every nonnegative function of the full
  physical point, including its key.
* `Replay` requires that on every supported usable installed win
  with charge below one, an invariant holds at step zero, propagates
  to every next step up to a chosen finite endpoint and implies
  activity and a held image there. The endpoint may depend on the
  joint point and may be zero.
* The expected charge is at most `17 n / 2^256`. For the minimization
  below first impose only the preceding two conditions.

The other choices are the physical data of §1 and an admissible
keep as in §4. In particular there is no condition identifying
the installed key with the image key.

**Refresh identity on usable mass.** At the actual salt positions
L is unchanged if `canonicalTrial` replaces `refreshedTrial`. Fix
the secret and attach the bit `U(sk,t)` to the output of the
canonical trial on table t. Apply `F/Resample21.renew_mean` to
this augmented output and the conjunction of that bit and the win.
For t obtained by placing the fresh message words into x,
`F/Positions21.preserved` 64–68 gives `f(sk,t) = f(sk,x)`.
The bit on the renewed side can therefore be taken from x. Average
over the secret. This proves the claimed usable identity, even with
an arbitrary extra weight in [0,1] depending on f by the same
partition argument. A refresh at a general placement need not
have this property. The subsequent packet redraw and installation
of `F/Canonical21` 69–72 are still inside the trial. No assertion
that f is stable under that installation is needed for this step.

**Least charge for the constructor.** Among all admissible keeps,
all auxiliary laws and projections with `Projects` and `Replay`
at these data, the minimum joint mean charge is

    δ* = max(0,L−A).                                                (2)

For necessity, a supported usable win with charge below one must
project actively to a held win by replay. Its image lies in G by
(1). Apply `Projects` to the indicator of G. The remaining usable
wins each cost at least one. This proves L ≤ A + E charge.

For sufficiency choose the keep of §4. Let `m = min(L,A)`.
Use the actual installed key and trial first. For the auxiliary
coordinate use an option of a full physical point. At a usable
win, when m > 0, assign

    Prob[some y | k,t] = (m/L) · ρ({y}) [G(y)] / A,
    Prob[none   | k,t] = 1 − m/L.

Everywhere else put all mass on none. This is a normalized
finite law whose support consists of its positive atoms. The two
original laws and their events specify this sampler. It only
needs the key and the Boolean and count returned by the trial.
Carry precisely the some points. Map those to y, and give the
irrelevant none case any fixed physical point. All component
types are inhabited by their normalized draws before filtering.
Charge one just for a usable win with none, zero otherwise.
Take `steps = 0` and `sync = True`. At every supported unpaid
win the auxiliary value is some y with G(y). Both activity and
the true held flag follow, proving the finish clause. Start is
trivial and there is no successor step.

For m > 0 the active image of each physical point has mass

    L · (m/L) · ρ({y}) [G(y)] / A = (m/A) ρ({y}) [G(y)] ≤ ρ({y}).

Thus all nonnegative tests pass, including infinite values under
the convention `0 · ∞ = 0`. For m = 0 the active image vanishes.
The exact charge in both cases is L−m. This proves (2). The key
can change on projection, as allowed by `Projects`. If
one additionally requires a given partition label to agree, the
same proof on each class j gives the sum of `(Lⱼ−Aⱼ)₊`. Imposing
that condition without need can lose mass.

Consequently `fromProjection` with these physical data can be used
exactly when

    L ≤ A + 17 n / 2^256.                                           (3)

This criterion applies to the stated projection test. A comparison
that subtracts the signed side cost before taking a positive part
can yield a different condition. See [Salt §7](Uniform2754WorkerThreeSalt.md).
The charge here is the staged part `17n/2^256` of
`C = n·perAction = 17n/2^256 + 4n/2^272` in
[Paid (8)](Uniform2754WorkerThreePaid.md). It can be used once.
The separate mean of at most `n/2^272` in §7 fits in the remaining
part of C. The projection criterion gives neither a proof of (3)
nor a positive lower bound for A.

## 6. Where a direct identification of the draws stops

Consider instead a draw that fixes the exterior and a control mask,
then draws the local table uniformly from the subset S consistent
with that mask. At fixed k,e in ρ the table has the counting law
on the whole space. The discrepancy persists even if the right
dispatch can read the mask.

Here is the capacity test on any proposed identification preserving
these labels and the table. Grant that their *outer* masses have
already been matched and are positive. Take a nonempty proper S of
size s in a space of size N. Write h(w) for the conditional
probability of carrying the left row given w in S, after integrating
its other coins. At the single-table test `Projects` requires

    h(w)/s ≤ 1/N,       that is,       h(w) ≤ s/N                    (4)

at each such w. For an exact outer-label and table projection the
least deletion of this proposed sublaw at the table level alone is

    (1/s) Σ_{w∈S} (h(w)−s/N)₊.

Indeed truncate each mass to 1/N. More coordinates may impose
further restrictions. In particular transporting the whole
conditional draw would lose at least 1−s/N, even if a fresh
comparison on that slice is perfect. For two equally probable
masks partitioning two fair tables into singletons, the
conditional law and the independent product have identical
one-coordinate marginals. The set “table belongs to its mask”
has mass 1 in the first law and 1/2 in the second. Averaging the
masks has not verified `Projects`. The test only applies when
those labels are being identified. The optimal law of §5 does
not impose this identification.

There are two other changes of statement in `R1Join` and
`R1Exchange`. They compare to a sum of sampled strikes on a
detached path and allow a first difference to be paid there.
That sum gives no lower bound for A. For example, at a step j
as in E a single eligible continuation suffices to exclude a
win. Its sampling probability could be arbitrarily small. For
C a first-stamp exclusion is stronger than eventual recognition
at some time. A proof using the first stamp must obtain it from
a further property of the installed rows or strengthen the
definition consumed by the argument.

**Conclusion for the reference service.** To finish by this route
one needs a choice of basis, dispatch, seed and oracle realizing
enough of the right-hand probability in (3). In particular one
must account for the actual fixed failure data after coefficient
redraw, the law of successful owner controls under the full W
draw, correct replies or the suffix exclusion at E, and the
absence of C or a bound on the resulting shortfall. No choice
establishing (3) follows from the uniform-on-S construction.
This locates the obstruction in that direct proof.
Other choices could still satisfy (3). A direct estimate against a
changed, mask-conditioned, sampled meter would require its own
comparison and a proof that the schedule bounds that meter.

## 7. A sampled route and what it can keep

The viable use of a distribution conditional on S is to integrate
a price on S directly. Here is the accounting statement, spelling
out the law changes relative to (3). It is conditional on the
physical inputs below. It does **not** go through
`fromProjection`.

Take a product draw before any mask restriction. Let e hold the
exterior, structural controls and pre-draw auxiliary data, with probability p(e). With N
equiprobable local tables at e, partition them by the actual
control mask into nonempty classes S. On each class use weight
`p(e)|S|/N`, then T uniform on S. If the exterior is included
in the table, N counts the completions at that exterior. The
class weights sum to p(e) and multiplication gives p(e)/N at
each original table. Further splitting or merging classes must
preserve this identity. In particular use the *induced*
distribution of failure labels, retaining its dependence on the
carry. Supply the schedule hypotheses for this distribution.
The fixed forest for `F/Fixed21` does not give them automatically.

Take independent lift banks and exterior defaults at the stage
specified by their kernels, and one independent tape d. The
inactive copy can be another uniform table from the same
nonempty S when the two complementary owner diagonals stay in S.
Swapping inactive blocks of two such tables is then an involution,
so the resulting diagonal is uniform in S. This is the use of
`R1Splice`. It does not make the diagonal uniform on all tables.

For the comparison take U to be the pair of the local table and
an independent default table, with different address tags. At a
fresh read on the detached path assign at most one cell, either
a scheduled vacant local slot or an ordinary default used by
the raw reconstruction. Require the exact source predicate by
address, no consultation of default contents by the simulated
path, distinct assignments, and dependence of a choice at i
only on the strict tape prefix. Require that replacements at
reachable cells preserve membership in the class and the whole
schedule on every tape (`OpenOn`). The move writing d at each
assigned cell and returning the old word in that tape slot is a
bijection of the class product. Indeed the schedule at the
moved table is the old schedule. In order, reconstruct earlier
d entries, find the next address from that prefix, and read
the new cell there, or the unchanged tape slot if unassigned.
Distinctness ensures no later write destroyed it. Restore the
old cells from the returned slots. Equivalently this constructs
a left inverse on a finite set mapping into itself. Thus the
installed reward on the moved draw has the desired mean **if**
the pre-move reconstruction has the installed marginal. The
tagged schedule and this marginal must both be justified for
the actual program. The old local schedule by itself has no
provision for moving the second table.

Let V be the filtered installed win on that move. At unusable
labels pay one. On usable labels ask for the sampled inequality

    V ≤ D + H₀ + I + J + X + R.                                    (5)

Here D is the local input loss, H₀ counts other missing-input
events, I is one union of the digest signal and the output
marks, J is the first nonclear debit, X contains the exceptional
stages including late completions, and R is the remaining unpaid
flag. Use all on this same continuing draw. An explicit definition
of R is to mark a positive V for which none of the other terms
pays a unit. The first unequal action or the agreeing terminal
acceptance must then be excluded or priced on that draw. The
physical content is the bound on R. There is no existential
test over a second tape in (5).

The following are sufficient estimates.

1. For D retain `O/ServicePrice.charge` 69–71 at the nonempty
   accepted class and fixed tape. It already gives the
   conditional-mean bound on that class. A changed channel must
   still realize its local history hypotheses. Average back with
   the class weights. No pointwise replacement of D is used.
2. On the full usable integral price each H₀ term on its own
   still-hidden coordinate, preserving the prefix, usability and
   the fee assigned there. Do not first condition on V, on a
   clear run or on a particular complete auxiliary tuple that
   fixes the hidden value. Carry these prices together with
   the local prices and **one** I through the stopped estimate.
   Require the resulting mean plus the unusable payment to be
   at most `B = Refined.reducedTier · allowanceAt(n) + 2^−160`.
   This needs the extended ordinary branches, the grouped
   predecessor reserve of A2, digest continuation, strong and
   rare schedules and their joint failure bounds. It is not a
   consequence of the old silent exterior step.

   In `Alias29ExternalRefined.lean` 92–98, `reducedTier` is
   `1+3α` for α=`massBound`. Thus B includes the unusable payment
   and uses `(1+3α)·allowanceAt(n)`. The necessary test U(n) of
   [Threshold §2](Uniform2754WorkerThreeThreshold.md) concerns
   usable mass only. It has coefficient `1+2α` and includes C.
   That proof retains the strong and weak weights in the same
   law. Substituting B for U(n) there would change the test.
3. Require the usable means of X and J to be bounded respectively
   by `17n · 2^−256` and `n · 2^−272`, and require R zero almost
   surely on usable draws. The former is the complete staged
   allowance including the seven tests of A2. The reference
   `O/PhysicalExpense.charge_fit` bounds its own seven-slot
   expression by `8.251n · 2^−256`. It is neither an extra line
   nor a proof that every physical stage has been classified.

Then integration of (5), followed by one installation-bias factor
β and the external fixed payment F, gives

    Pr[win] ≤ F + β (B + n (17 · 2^−256 + 2^−272))
            ≤ F + β (B + n · perAction)
            ≤ F + n · 2^−127.

The last step is `F/Outer.pay_limit` for n ≥ 1. In units of
`n · 2^−272`, the first two variable debits total 1,114,113
against 1,114,116. With the two separately proved or assumed
fixed exclusions totaling `F = 2 · 2^−132` outside the bias,
the last expression is `Q · 2^−127 − 62 · 2^−132`. With the
single reference exclusion `F = 2^−132` the difference is
`63 · 2^−132` instead. Use only the exclusions justified for
the service at hand. Neither the variable difference nor this
arithmetic supplies a missing event estimate. There is no second
`mean_gap_le`, retained-award charge or packet factor here.

## 8. Referee checks

* In §2 verify the recognized branch without assuming `Clears`.
  The unrecognized branch is filled with the honest word even
  if an earlier input was unavailable.
* In §3 check the extra half-degree-zero target, `publicSet` of
  the prefix **before** time a, alarm clipping and all visited
  message inserts. Retain the successful cursor as well as the
  equality of panels.
* In §5 test the active sublaw pointwise, including zero masses,
  and keep the usable bit at the correct time in the left trial.
* In §6 distinguish a comparison conditioned on S, a projection
  carrying only some rows, and a right law with freely changed
  keys. Only the first two with the stated label constraint face
  (4). The unrestricted comparison still faces (3).

Run `python3 -IB scripts/Uniform2754WorkerThreeProjection.py` from this
directory. The [exact check](scripts/Uniform2754WorkerThreeProjection.py)
compares the two sets of violating logs in 5,602 fixed, binary
examples of length at most four, the auxiliary allocation against
finite packing in 11,880 examples, and the slice formula against
pointwise truncation in 7,272 examples. It also checks the two-table
example and the budget differences. The log examples assume the
slot and recognition invariants. They test the quantifiers after
those reductions, without instantiating the reference service.

Python 3.11 and 3.14 produced identical stdout with SHA-256
`4d7693aadc435f6bfe2aeef335e04dd3311f659bca9e3cedfee548e886c8566a`.

The allocation uses three atoms in eighths and the slice tests
use N ≤ 6. These exercises do not check the refresh identity,
the installed bound (3), the reduction of the real process to (5)
or the behavior of any physical service. The
[negative checks](scripts/Uniform2754WorkerThreeRejections.py)
are a separate run. Use
`python3 -IB scripts/Uniform2754WorkerThreeRejections.py` with the
three sibling scripts. It verifies the original source and
output hashes before applying the eight Projection edits, one
at a time in memory. All eight trigger assertions. This tests
the sensitivity of the examples to those particular changes.
