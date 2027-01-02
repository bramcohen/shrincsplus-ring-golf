# The stage chain on transcript fibers (CERT.3.2.7, shared with the fresh case)

This is the induction of SignerReplayPrice2752.md, section "Conditional
cost of the remaining stages", on an abstract finite table space. It is
the common core of `htail_fiber` (the fresh tail after a shared prefix) and
of `hfresh_w` (a wholly fresh selection). The Lean is
SignLogCapMomentChain2752. It uses only Mathlib.

## Setting

X is a finite type (the tables) with the uniform mean 𝔼. There are N
stages, numbered n = 0, …, N − 1 in execution order. For n ≤ N:

* `τ n : X → T` is the transcript on entry to stage n. `τ 0` is the
  incoming transcript (for a shared scan, the post-prefix transcript).
  Transcripts refine: τ (n+1) x = τ (n+1) y implies τ n x = τ n y.
* `reach n x`: stage n is entered. For a stage n < N, `S n x` says it
  passes, `F n x` says it fails, and `C n x` is its charged blocks.
* `Q n x ≥ 0`: the remaining quote from the entry of stage n. It is R
  raised to the blocks charged from there, times the value at the stop.

Here R ≥ 0, v ≥ 0 is the value after a failure, and Yout ≥ 0 bounds the
quote after the last stage (the successful output).

## Hypotheses

1. Step. For n < N and reach n x:
   Q n x ≤ [S n x] R^(C n x) Q (n+1) x + [F n x] R^(C n x) v.
2. Reach. reach n x and S n x imply reach (n+1) x.
3. Measurability. On a class of τ (n+1), the values of reach n, S n and
   C n are constant.
4. Laws. For every class c of τ n:
   𝔼 [τ n = c ∧ reach n ∧ S n] R^(C n) ≤ A n · 𝔼 [τ n = c ∧ reach n],
   𝔼 [τ n = c ∧ reach n ∧ F n] R^(C n) ≤ f n · 𝔼 [τ n = c ∧ reach n],
   with A n, f n ≥ 0. These are the fresh physical indicator laws. They
   are separate obligations and are not proved here.
5. End. reach N x implies Q N x ≤ Yout.

Define Y N = Yout and Y n = A n · Y (n+1) + f n · v. All Y n are
nonnegative.

## Claim

For every n ≤ N and every class c of τ n:

  𝔼 [τ n = c ∧ reach n] Q n ≤ Y n · 𝔼 [τ n = c ∧ reach n].

## Proof

Downward induction on n. At n = N this is End, taken pointwise.

For n < N, by Step the left side is at most

  𝔼 [τ n = c ∧ reach n ∧ S n] R^(C n) Q (n+1) + v · 𝔼 [τ n = c ∧ reach n ∧ F n] R^(C n).

The second term is at most v f n 𝔼 [τ n = c ∧ reach n] by the F law.

Split the first term over the classes c' of τ (n+1). Fix c'. If no
point of c' satisfies the event G = (τ n = c ∧ reach n ∧ S n), then G is
false on the whole of c' by Measurability and Refinement, and the
c'-part is 0. Otherwise take y in c' with G y. Then G holds on all of c'
and C n = C n y there. By Reach, reach (n+1) also holds on all of c'. So
the c'-part is

  R^(C n y) · 𝔼 [τ (n+1) = c' ∧ reach (n+1)] Q (n+1)
    ≤ R^(C n y) · Y (n+1) · 𝔼 [τ (n+1) = c' ∧ reach (n+1)]      (induction)
    = Y (n+1) · 𝔼 [τ (n+1) = c' ∧ G] R^(C n).

Summing over c' gives Y (n+1) · 𝔼 [τ n = c ∧ reach n ∧ S n] R^(C n). By
the S law and Y (n+1) ≥ 0, this is at most
Y (n+1) A n 𝔼 [τ n = c ∧ reach n]. Adding the two terms gives
Y n 𝔼 [τ n = c ∧ reach n].

No independence between a pass and its charge is used. The charge is
fixed on each outgoing class, as in the paper.

## Use

For a shared scan at stratum s, stage 0 is the fresh stage s that
starts at `prefTime` (SignLogCapMomentPrefix2752). Then come the lower
stages, the owner, and the output as the end. Q 0 is
R^(tailCost) · V(live (i+1)). For a wholly fresh selection the chain
starts at stage 3. The width enters only through A, f at the owner, as
the affine form s_aff z_w + u_aff (`width_affine_mean`).

## First-hitting stages (`hit_chain`, in this module)

A run `run x : ℕ → St` and observations `obs T x` are given, with

* hdet: obs T x = obs T y implies run x m = run y m for all m ≤ T;
* hmono: T ≤ T' and obs T' x = obs T' y imply obs T x = obs T y.

`firstAfter P a x` is the least m ≥ a with P m (run x m), or a if there is
none. Let e 0 = e0 and e (n+1) = firstAfter (Stop n) (e n). So e is
monotone. The class of stage n is stageObs n x = (k ↦ [k ≤ n] e k x,
obs (e n x) x).

* Refinement: equal stageObs (n+1) gives equal e k for k ≤ n+1, and equal
  obs at e (n+1). By hmono the obs agree at e n ≤ e (n+1).
* Measurability: equal stageObs n gives equal e k for k ≤ n, and by hdet
  equal run up to e n. So any g (e k) (run (e k)) with k ≤ n agrees.

Take S n = Pass n at e (n+1), F n = Fail n at e (n+1), reach n = r0 at
e 0 and S k for all k < n, and C n = cost at e (n+1) − cost at e n. Then
reach, S and C are of that form with k ≤ n+1, and `chain_fiber` applies.
No stop needs to exist: when there is none, e (n+1) = e n. The class
carries the stage-end times, so hdet is only needed at a fixed T.

The entry event r0 is any event on samples that the stage-0 class fixes
(hr0). It need not be a function of the run state.

## The tail step (`tail_chain`) and the htail_fiber form (`tail_fiber_sets`)

Take Q n = R^(fee − B(e n)) · V, with B = blocks of the run state. It is
monotone along the run (hblocks). Also 0 ≤ V. At a reached stage:

* hcover: the stage ends in a pass or a failure;
* hpass: at a pass, B(e (n+1)) ≤ fee;
* hfail: at a failure, fee = B(e (n+1)) and V ≤ v.

At a pass, B(e n) ≤ B(e (n+1)) ≤ fee, so fee − B(e n) = C n + (fee −
B(e (n+1))), and Q n = R^(C n) Q (n+1) exactly. At a failure, fee − B(e n)
= C n, and Q n = R^(C n) V ≤ R^(C n) v. If both hold, the other term is
≥ 0. This is hstep, and `hit_chain` gives the stage-0 bound.

`tail_fiber_sets`: index the classes of any O by the class set
{y | O y = O x}, a finite type. A bound on each O class with value Y0 ≥ 0
then gives, for any class set d, the htail_fiber form: LHS with entry
event r0, RHS with any wider event Ev ⊇ r0 and any Y ≥ Y0. If d is no
class set, both sides are 0. In use, τ_pref is the class set of
stageObs 0, r0 = (τ = c ∧ live i = j ∧ shared ∧ strat = s), Ev = (τ = c ∧
kind of the class at the scan reply = shared s), r0 ⊆ Ev by
hshared_kind, and Y = s_aff z_max + u_aff ≥ back 0.

## Next cut (SignLogCapMomentNextCut2752)

Over the abstract run of Cuts, let cut i be at time n with count j. A
stretch (n, t] is quiet when no unfinished state before L in it is ready
for cut i+1 (at count j or j+1). Cut i+1 is the first such ready time
after n, so:

* next_after: after a quiet (n, t], cut i+1, if any, is after t;
* next_at: if (n, t) is quiet and t is ready, cut i+1 is at t;
* fee_ge: after a quiet (n, t] with t ≤ L, comp t ≤ fee (i+1). If cut
  i+1 is not live the fee is comp L ≥ comp t. If it is live, it is comp
  at a time after t;
* fee_at: at a first ready t with cut i+1 live, fee (i+1) = comp t;
* fee_le_late: for t ≥ L, fee (i+1) ≤ comp t. Live cuts are before L;
* fee_le_exit: if the run stops at t ≤ L (unfinished is closed downward
  and comp is stable after the stop), and (n, t] is quiet, then
  fee (i+1) ≤ comp t. A live cut after t would be unfinished.

These give hpass (a pass end is quiet and not ready) and hfail at a
ready end with a live next cut, at t ≥ L and after a stop. The one case
left is a ready end whose cut i+1 is not live: there the fee is comp L,
and hfail needs comp L ≤ comp t (hclosing, an open question to primary).

## The concrete chain (SignLogCapMomentTail2752)

Fix sk, the keygen computation `top`, keyed-view witness data, a message
m, a live cut i at level j and a stratum s < 3. The fresh tail has
N = s + 1 stages, all after the shared prefix. The layers of stage n < s
are ht(s−1−n) rows (for s = 2, first ht1 then ht0). Stage s is the
owner.

**Run prefixes.** `calls (execute n z)` is a prefix of
`calls (execute (n+1) z)`, since one step either asks one query first or
none. So if two tables agree on the calls of the first T steps, then by
`eval_on_calls` the runs agree (state, exit, blocks) at every n ≤ T.
`transcriptAt top T` reveals the replies at those calls and at the keygen
reads. Equal `transcriptAt T` means the runs agree up to T (at D
coordinates from the revealed replies, and off D both answer 0).

**Stage ends.** `firstAfter P a` is the least m ≥ a with P m, or a if
there is none. Let e 0 = `prefTime`, the entry of stage 0. Stage n ends
at

  e (n+1) = firstAfter (Stop_n) (e n),

where Stop_n at time m says the run is unfinished in state StageEnd of
the stage's layer (the entry of the next stage), or in a Cut (i+1) state,
or has exited. For the owner stage, Stop is Cut (i+1) (j+1) or an exit.
Then:

* reach 0 is the htail_fiber event at the sample: the class, live i = j,
  kind shared, and stratum s.
* S n: the stage ends in the next stage's entry (for the owner, an exit
  that is not a cut). F n: it ends in a Cut (i+1) state or an exit.
* reach (n+1) = reach n ∧ S n. C n = blocks(e (n+1)) − blocks(e n).
* τ n = transcriptAt (e n). Its classes refine, because e n is fixed by
  the run up to e (n+1) (the first hit is read off the agreeing
  prefix). reach n, S n and C n are fixed by the run up to e (n+1). This
  is Measurability.
* Q n = R^(fee(i+1) − blocks(e n)) · V, with V = (live (i+1)).elim 1
  value. Then Q 0 = R^tailCost · V, the htail_fiber integrand.

**Step.** On a pass, fee(i+1) ≥ blocks(e (n+1)) ≥ blocks(e n) (runBlocks
is monotone, and the next cut is not before e (n+1)), so Q n = R^(C n) Q
(n+1). On a failure the next cut is at e (n+1), or the run stops there.
Then fee(i+1) = blocks(e (n+1)) and Q n = R^(C n) V with V ≤ v.

Inputs taken as given (named premises of `htail_concrete`):

* the per-stage laws hS and hF on these stage transcripts (the fresh
  physical indicator laws, SignerReplayPrice2752.md);
* `hpaid_level`: after a paid scan at level j the next cut is not at level
  j, so on a failure V ∈ {value (j+1), 1} ≤ v, with v = max 1 (value
  (j+1));
* `hnext`: at a pass the next cut is not before the stage end, and at a
  failure it is at the stage end. These follow from the segment bounds
  only if the rows reach no spurious ready state mid-row. So they stay
  premises until a row invariant supplies them.

The conclusion is htail_fiber with Y_tail := back N A f v Yout 0, for
A, f chosen per post-prefix class (the width is fixed there). Any
s_aff z_max + u_aff ≥ Y_tail then gives the Replay form.

## What SignLogCapMomentTail2752 proves

Fix sk, the keygen computation top, keyed-view data tree0 and mark0, a
message m, a cut i, a level j, a stratum st and an entry event r0 on
tables. The stage pass predicates `Next n` are arbitrary. The stage
context is ctxOf g = (keyView, h(seed), h(index i), r0 g). It holds the
two replies that the stops read, through repHash and the congruence
lemmas. So the stops are functions of (time, run state, context).

* Stop of stage n at t: not (t < L and unfinished), or Next n, or a cut
  state for cut i+1 at j or j+1 (readyC). Pass: unfinished before L,
  Next n, not a cut state. Fail: not unfinished before L, or a cut state.
  A stop always exists (t = L), so hcover holds.
* quietC: if live i = j and the earlier stages passed, no unfinished
  state before L strictly between cut i and the stage end is Ready for cut
  i+1. Before the prefix end this is prefix_quiet (the first hit of
  hitAt). After it, it is stage_quiet.
* hpass: a pass end is quiet and not a cut state. So by fee_ge the blocks
  there are at most fee (i+1) = Cuts.cut (i+1) (feeAt_succ_cut).
* hfail at the end t:
  * t ≥ L: fee_le_late.
  * Stopped before L: fee_le_exit (runOpen_down, runBlocks_stable).
  * A Ready state: t > cut i (a scan state of cut i is not Ready for cut
    i+1, by its x25 register), next_at and status_of_ready give a live cut
    i+1 at t. So fee = comp t (fee_at).
  * A limit state (not Active, pc 0x136c): hclosing says no blocks follow
    it, so fee ≤ comp t.

Inputs taken as given in `tail_concrete`:

* hlive (r0 implies live i = j);
* hclosing (no blocks after a limit state, an open question);
* hfailV (V ≤ v after a failure);
* the stage laws hS and hF on the stageObs classes;
* hend (the owner output).

`htail_concrete` restates the stage-0 bound on class sets, with Prefix's
tailCost, in the htail_fiber form.
