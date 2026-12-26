# From the 2,752-byte machine to the installed trial

Paper proof for T4 at K = 5713. Source links fix the public tree at
`b28dac0b` except for the later live-machine lemmas at `59b3ec75`.
The argument below gives a replacement for the top of the reduction,
including the count on a winning path. Equations (1)–(5) and the
assembly of the cited results are paper arguments. The price of the
observed wins remains open.

**Use the actual machine on every table outside the top miss.**
Assume the traced signing path there, including its rejecting exits.
The fixed loss then fits **one** allowance of 2^−132. The
`LocalMatches` obligation and the intermediate 2,754-byte service
drop out. In particular there is no need to change the signing
horizon, prove a comparison to a longer scan or pay for a second
copy of verification. If a separate cutoff is needed for an
auxiliary comparison, §5 gives the cost and its conditions.

The other issue is how to charge the wins remaining on the installed
side. [Payment after trimming](Uniform2754WorkerThreeAdjusted.md)
gives an adapter with the ordinary charge on the same horizon.
It states the residual event that must be covered, including the
case where no guess was made.

## 1. Statement

Fix a submission s of size 2,752, any player and any natural Q.
Write pg for [`machinePrograms s`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29ColumnContest.lean#L46-L79).
Thus each program runs the image and returns its optional output,
preserving every oracle call. Use `InstallGame.wins Q` with the exact
[log and freshness tests](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/ShrincsGolf/Security.lean#L62-L106).
Put β = [`biasFactor`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Rates.lean#L10) = 1 + 2^−80.
The following inequality holds with no assumption about the
distribution of answers **after** a successful key search.

    Pr[win within Q in s.securityExperiment]
       ≤ δ + β E_{k∼original D} observedWin(trial, wins Q, k).       (1)

Here δ bounds the probability on the original law of a Boolean
deletion test X(sk,h). The test may depend on the whole table.
It is evaluated again on the resulting table inside `trial`.
Take the following inputs.

* D is a common finite domain covering
  [`InstallGame.domain pg player`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalGame21.lean#L16-L31),
  every coefficient request for every chosen seed, the tests, and
  any other table coordinates used below. In particular include
  the key-tree and sign footprints for all sk and all messages
  when their runs are inspected. Include all one-block sites when
  needed for the physical comparison. Finite unions suffice by
  [`footprint`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29ColumnContest.lean#L185-L195), with finite
  key, message and packet sets. The extension H(h) always means
  `extend D ∅ h`.
* For each key choose a 128-bit seed σ(sk), with
  `cover sk i` proving `request (σ sk) i ∈ D`. Use the actual seed
  of the coefficient reads in an application. Optionally choose
  an [`Experiment.Placement`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29ColumnExchange.lean#L13-L15)
  on D per key with finite index set J. Its pick is an embedding
  unchanged by arbitrary replacements on its image. This is the
  required condition. [`Placement.refresh`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29ColumnExchange.lean#L52-L58)
  already gives the uniform refresh identity.
* A key k of [`original D`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29ColumnReseed.lean#L15-L20)
  is (sk,z), a uniform secret and an independent uniform table.
  Refresh z by the chosen placement, or leave it alone. Draw a
  uniform layout u in the image of `unpackCoefficients` and then a
  uniform raw packet table r in its fibre. Independently of these
  draws the original table supplies the remaining answers.
  Put h = `install (σ sk) D (cover sk) r (refreshed z)`. If X(sk,h),
  return (false,0). Otherwise use
  `runFixed (H h) (InstallGame.after pg player sk) 0`.
  This defines `trial k`. X is an outer Boolean test on data,
  evaluated before this `runFixed`. In the false branch no operation
  is inserted into `after`, so its tape, initial empty log and
  initial zero meter are unchanged.
  [`observedWin`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalProgram21.lean#L33) means
  probability of the indicated event under that trial.

The recommended X is [`Plan.lost sk`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752TopKey.lean#L79-L100)
evaluated on H(h). Use the same event for the signer paths in §3.
Assume `Plan.lost_bound` with its coverage, draws and implication
from a missing tree result to `EmptyRoot`. Then δ = 717/2^142
works by [eager evaluation](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/HonestOracleEager.lean#L22-L36)
on D, separately at each secret key. This test removes even a
fallback public key if the top tree failed. A plain keygen failure
already has zero win probability. A successful keygen alone does
not certify a usable top pair.

Since 717 ≤ 1024, (1) supplies the exact `top` inequality of
[`witnessed_point2752_36cStoreUA`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPTopPoint36StoreUA.lean#L39-L67)
as soon as the observed mean is at most `expectedValue keys amount`.
One can also take that mean itself, or push it through a
disintegration giving the same mean. The chosen law must supply
the candidate failure masks and every subsequent price on that
law. In particular the k in (1) need not be the smaller key used
to index those masks.

Explicitly let μ be `original D` and b(k) the value of `observedWin`
for the trial and the constant event family `(fun _ => wins Q)`.
For a different key law π, it suffices to give a probability kernel
R(t,k) with ∑ₜ π(t)R(t,k) = μ(k) and
∑ₖ R(t,k)b(k) ≤ amount(t) on the support of π. Multiplying by π(t),
summing and interchanging the sums gives exactly the desired
comparison to `expectedValue keys amount`. One may take R to be the
identity kernel when the key laws agree. These identities alone
supply no mask law or bound on the gap.

## 2. Proof of the transfer

At fixed sk let w(h) be `InstallGame.withKey pg player Q sk (H h)`,
a rational in [0,1] by [`chance_ok`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29External.lean#L14-L33).
Write v(h) = 0 on X, w(h)
elsewhere. Apply [`machine_experiment`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29ColumnContest.lean#L108-L123)
and [`InstallGame.eager`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalGame21.lean#L28-L56)
to identify the actual probability with the key average of E_h w(h).
On X, w ≤ 1 = 1_X + v. Off X, w = v. Average first over h and
then over sk to spend at most δ on the indicator, even if its
bound holds only in the joint average. The remaining term is
the unconditional mean of v.

At this same sk take

    I = replayInstallation (σ sk) D (cover sk) v (v ≥ 0).

[`replayInstallation`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalReplayPackets21.lean#L58-L74)
takes an arbitrary nonnegative rational reward. Its `value` is E_h v(h).
Its `ideal` is exactly

    E_{u uniform in layouts}
      E_{r uniform given unpackCoefficients r = u}
        E_{z uniform} v(install (σ sk) D (cover sk) r z).           (2)

Indeed `pay u` averages the last two variables, and
[`layouts_card`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalLayouts21.lean#L51-L53) identifies the
outer denominator. The fibres are nonempty on the image by
[`matched`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalRedraw21.lean#L9-L26).
Apply [`installationMean`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalInstalled21.lean#L43-L67)
to the uniform prior on secret keys. This pays for the mean of v
by β times the key mean of (2). The casts into `ℝ≥0∞` preserve
all these finite nonnegative means.

For each resulting h, the conditional win probability of the last
step of `trial` equals v(h). The branch returning (false,0) fails
`wins Q` even when Q = 0. Off X the program has win probability
`ofReal (w(h) : ℝ)` by `withKey` and `chance_ok`. This statement
holds pointwise in sk,h before any rearrangement of sums. Expand
the outer binds of `trial` by taking the expected probability of
that last step. For a fixed r, [`tableMean`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29ColumnEager.lean#L37-L46)
identifies the z-average of this probability with the cast of
`I.run r`. This is the step premise of [`redraw_mean`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalRedraw21.lean#L14-L28)
with payment the win indicator. It yields exactly (2) when the
table is drawn inside the packet bind. Commute that draw to the
outside at fixed sk, as in
[`swapDraw`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalCanonical21.lean#L55-L65).
[`renew_mean`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalResample21.lean#L18-L34)
allows the optional placement before installation, since it
preserves the expectation of the **whole** continuation including
X. This proves (1). No independence of X, layout, key and win
has been used. In particular a positive reward after an exchange
is tested on the table that actually earned it. Refreshing after
installation instead would require a separate argument about
the overwritten cells.

**Packet scope.** The proof uses the fixed
[packet set](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754ImagesLayout.lean#L7-L23) and
[request embedding](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754ImagesAddress.lean#L6-L50).
They are legitimate coordinates even if only a subset is read.
No 2,754-byte buffer occurs in (2). For layer l the numbers of
trees are 1024·512·412, 512·412, 412, 1. The group counts are
43, 83, 43, 35, with final group sizes 8, 8, 8, 4.
For a group of a leaves, [`coefsM`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29TreeCoef.lean#L68-L74)
reads a+1 words, at call indices 0 through a, for 2a+1 field
elements. The rank, carry and offer tables of a signing
judge do not enter [the density bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754ImagesBias.lean).
The raw answers must stay available. By
[`read_installed` and `untouched`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754ImagesFill.lean#L13-L32)
they are exactly r on gathering, with the remaining coordinates
unchanged. This is a proof about a change of measure. To interpret
the changed coordinates as the candidate's actual coefficients,
prove the address, grouping, possible padding, bit order and
reduction at every invoked position, including the last groups.
One cannot infer these facts from the density bound.

**Replacement map.** The proof of (1) uses the generic lemmas in
the middle column directly. It does not assert new instances of
the specialized declarations in the first column.

| Specialized step | Replacement | Input still needed |
|---|---|---|
| [`LocalMatches`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754ImagesKeptLazy.lean#L106-L118), [`allCalls`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalAllCalls21.lean#L38-L40), [`excludedMean`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalEager21.lean#L60-L68) | One table test X with E 1_X ≤ δ | Top miss cover, plus §5 only if another test is used |
| [`liveValue` through `experimentBound`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalEager21.lean#L58-L108) | w, v, `eager` and `installationMean` | Same pg, D and X on the whole path |
| [`canonicalTrial`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalCanonical21.lean#L67-L88) and [`refreshedMean`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalFixed21.lean#L57-L69) | (2), `redraw_mean`, `renew_mean` | The installation and exact physical law for the downstream interpretation |
| [`top_of_experiment`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPSupply.lean#L78-L89) and [`top_fixed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FinalPTopFixed.lean#L70-L86) | (1) with `machinePrograms s` | Comparison of the resulting observed mean to the amount used in `top` |

## 3. What a positive row gives the meter

The meter counts **occurrences** of hash calls. On a table used
for a win let H denote the full extended hash. Use the same H for
key generation, every signature, the player's hash queries and
the final verification. Here are sufficient physical inputs for
the call premises in [`Network.Valid`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverOuterMeterActual.lean#L36-L59).

**Key.** Assume [`KeyEvidence`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Assembly2752.lean#L21-L29) for s.
[`mfloor_of_key`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FloorBridge.lean#L67-L72)
gives at least three key calls for every sk,H.
[`Keygen.Local.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Keygen2752.lean#L139-L155)
gives the exact public key. Off `Plan.lost`, `isNone` of the
evaluated tree is false, so the tree returned `some x`. Then
`(some x).getD plan.fallback = x` in `Local.run`. Applying the
output map of pg leaves `some (evalWithAnswerFn H (plan.root x))`.
Taking the network's public key to be this root proves `pk`.
If the network uses a reconstructed key,
its equality to this result on all positive rows has to be proved.

**Signer.** For each sk,m assume the head and traced body fields
of [`CandidateImage`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752ImageAbstract.lean#L43-L81)
for this same lost event, with positive fuel N and slots B,
N ≤ 2^64 (`fuel_len`), B < 2^64, reserve and strict cycle room.
Use N = 2^25 and B = 26
on the candidate. A mark and job may be fixed after the tree is
read, provided the indicated path facts hold on each H being used.
Only the path facts at H enter this argument. No distributional
claim about those choices follows.

Let s₀ be the entry state, t the salt `start (H (seed s₀))`, and
J the indicated job. Outside the lost event there is a setup list
a such that

    Asked.calls H (pg .sign (sk,m))
        = a ++ Asked.calls H (loop J m t N B N 0 []).               (3)

Here [`Asked.calls`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752AskedReads.lean#L12-L26)
is an ordered list. Its length is [`Contest.calls`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29ColumnContest.lean#L404-L424)
by induction on the oracle computation. A pure return contributes
zero. For a query q, both recurrences add one to the quantity for
the continuation at H(q). By `calls_bind` a pure final mapping
appends the empty list. Equation (3) includes failed signatures.

To prove (3), lift the entry prefix with
[`Prefix.exists_trace`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752TracePrefix.lean#L13-L43)
to obtain a. For **every** endpoint of that prefix satisfying the
postcondition, [`calls_of_image`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752ImageAbstract.lean#L164-L179)
gives a `TEnd` whose trace is the same right-hand loop list. Here
one can also use [`trace_end_calls`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752TraceImage.lean#L226-L248)
directly on the body field. Substitute the trace equality before
using [`TEnd.of_prefix`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752TraceImage.lean#L25-L45).
The resulting `TEnd` starts at s₀ and ends at the prescribed
issuing or rejecting HALT.

For clarity, the interpreter step of this argument is as follows.
On a `TPrefix` ending at such a HALT, for every interpreter fuel n,
either the interpreter returns `unfinished` or its list of hash
queries is exactly the trace index. Induct on the prefix, keeping
n general, using [`execute`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/ShrincsGolf/Riscv.lean#L203-L223).

* At zero fuel the unfinished branch applies. At `next` with
  positive fuel the mode-one ECALL ends with an empty list
  for either exit code.
* In `steps` induct inside the hash-free `Steps`. Each ordinary
  instruction with fuel left recurses at the indicated next
  state. The map charging its cycles changes neither the exit
  nor the list.
* In `hash`, `QueryAt` gives the input q, mode and validity.
  The list starts with q and the tail recurses with one less
  instruction from `writeHash s (H q)`. Charging the blocks
  preserves the exit and the list.
* `weaken` leaves the trace unchanged.

This is the [ordinary and hash recursion](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/IssuedPaths.lean#L63-L97)
with the trace retained. By [`run_of_image`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752ImageAbstract.lean#L126-L139)
and [`Run.cost` and the unfinished bound](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/SignVisitRun.lean#L55-L79),
strict room rules out `unfinished` at `CYCLE_LIMIT`. Both
[`Submission.run`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/ShrincsGolf/Programs.lean#L70-L78)
and `machinePrograms` postprocess purely, proving (3).
This uses no uniqueness assertion for prefixes with arbitrary
postconditions. The conversion from
[`TFixed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/SignGateTrace.lean#L35-L44) to `TPrefix` at the same indices,
including weakening, is [`tfixed_tprefix`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/59b3ec75649031deaff3c8d4ca6b9ba7a39c9c2d/src/Uniform2752SignLive.lean#L74-L79).

The later [`LiveMachine`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/59b3ec75649031deaff3c8d4ca6b9ba7a39c9c2d/src/Uniform2752SignLive.lean#L61-L69)
also suffices in place of the counter path. Use its head for a,
[`LiveMachine.calls`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/59b3ec75649031deaff3c8d4ca6b9ba7a39c9c2d/src/Uniform2752SignLive.lean#L222-L231)
at every live endpoint with the same initial history, job, base and
issued list as in (3), and [`LiveMachine.cost`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/59b3ec75649031deaff3c8d4ca6b9ba7a39c9c2d/src/Uniform2752SignLive.lean#L136-L145)
with strict room for the same unfinished-exit argument. Its
[`LiveMachine.loop_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/59b3ec75649031deaff3c8d4ca6b9ba7a39c9c2d/src/Uniform2752SignLive.lean#L210-L220)
gives the corresponding absence bit. The interpreter induction
above is needed on either path to get the list for pg itself.

At positive counters the first operation of
[`loop`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752Loop.lean#L46-L64) reads the message
at offset N−1−(N−1) = 0. No condition on the reply or on a
successful pick is needed. This proves `low` for every m. The
same reasoning at attempt index i < N gives offset i, including
the skip branches. [`Run.loop_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/SignVisitRun.lean#L91-L98)
also gives equality of the two absence bits. A trace equality
and an absence bit still leave the transmitted bytes to prove.
[`Signer.Plan.room`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/SignImagePlan2752.lean#L35-L71)
is conditional on the actual attempt prices. The scan excerpt
does not supply the entry and body proofs of (3).

## 4. Same Q, including the final verifier

Expand [`InstallGame.after`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754FinalGame21.lean#L16-L24)
and [`Compiler.after`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverExact.lean#L15-L24).
They have identical keygen, interaction, optional final candidate,
log test and `checkForgery`. More explicitly, push the destructuring
of the pair returned by `interact` into its continuation. On
(none,log) both continuations return false. On (some v,log) both
call `checkForgery pg pk log v`, then return the conjunction
with `WithinLifetime`. This preserves the counted computation.

To fix the player's coins, use
[`withCoins`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29ColumnCoins.lean#L15-L73) on
`count (Compiler.after pg sk player) 0` starting at coin index
zero. For example, take the following finite maximum before drawing
sk or evaluating any query.

    T = max_sk coinBound (count (Compiler.after pg sk player) 0).

The `withCoins` premise is 0 + `coinBound` ≤ T separately at
each sk. Thus the same independent law `TS T` works at every sk,H.
Fixing a sample tp from this law gives a deterministic replay.
The bound covers every continuation, including adaptive changes
of coin arity. We have used [`runFixed`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Alias29ColumnContest.lean#L382-L396)
on the counted computation in the sense that it is
`simulateQ (fixed H) (count after 0)`, with one application of
`count`.

Fix a winning sample with a returned key. Let Kc, A, S, V count
the key calls, player hash calls, calls inside the signing requests
and calls in the final check. Write J for the number of signing
requests, including those that returned no signature. Then

    Kc + A + S + V ≤ Q,    Kc ≥ 3,    J ≤ S,    J ≤ 2^40.
    length(Raw.eval events) = A + J + V ≤ Q−3 = q−1,  q = Q−2.     (4)

Indeed [`compile_eq` and `paid`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverExact.lean#L25-L74)
use exactly the floor and `low` of §3. Inspect
[`playerTree`, `finish` and `Raw.eval`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverRaw.lean#L28-L60).
Induct on the interaction prefix from the empty log. After any
prefix let a, j and s′ be the number of player reads, the number
of signing transitions and the sum of the costs of those transitions.
The accumulated non-key charge is a+s′, the emitted event length
is a+j and the current log has length j. These start at zero.
Coins advance the tape only. A hash increments a, emitting one
read. A signature adds its measured charge to s′ and one to j,
emitting one issue and appending one entry even on failure or a
repeated message. These are exactly the additions in `Raw.eval`.

The `none` finish loses. In the other branch use
[`hash_eval`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverRaw.lean#L61-L75)
with a pure final node. The extra charge and length are both V,
including repeated reads. The final Boolean forces
`log.WithinLifetime`, hence j ≤ [`LIFETIME`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/ShrincsGolf/Parameters.lean#L36) = 2^40,
and excludes any exact repeated pair. Substituting a=A, j=J,
s′=S gives both equalities in (4). Since each summand in S is at
least one, replacing S by J can only decrease the length bound.

[`under_exact`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverUnderExact.lean#L15-L38)
therefore preserves the result **and counter** on this win when
the player is restricted to min(q,`LIFETIME`) signing requests.
Use `paid` again on that execution. [`terminal`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2754TransportBottomDriverTerminal.lean#L42-L54)
gives the completed reverse event list at q. This does not grant
the player an extra suffix of verifier queries. In particular
the terminal annotation needed for descent must record the reads
already in `finish` and erase to that computation.

For an independent size check, if s has
[`VerificationCompressionLimit`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/ShrincsGolf/Statements.lean#L47-L51),
apply it at the submitted input. By the definition of
`checkForgery`, `machinePrograms`, `calls_bind` and `calls_map`,
V is exactly `calls H (s.run .verify input)`. This is at most
its number of compressions by `run_compressions_eq_calls_add`,
since the extra summand is natural. Thus
V ≤ ⌊4121·2752/5024⌋ = 2257 by
[`compression_limit_iff`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Verification2752.lean#L10-L19).
The [compression identity `run_compressions_eq_calls_add`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/HonestCompressionBlocks.lean#L54-L61)
holds for all programs. [`fixed_candidate_limits`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/VerificationFixedHash.lean#L171-L185)
supplies this premise given the stated paths and ordinary bound.
The verifier ceiling does no work in (4). In particular (4) holds
without any per-signature upper bound on S.

For 1 ≤ Q < 3 use [`floor_of_key`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752FloorBridge.lean#L73-L97).
For Q ≥ 3 split at Q−2 ≤ 2^127. On this branch 1 ≤ q ≤ 2^127.
Use (1) with (4) on the installed side, the actual Q in the event
and q in the action budget. This includes Q = 2^127+2. On the
other branch Q > 2^127, so probability at most one suffices.
These are the ranges of [`security_of_leaf`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/Uniform2752Leaf221Glue.lean#L47-L71),
whose `link` can be equality for the actual probability.

## 5. Optional block test and the size of the fixed loss

This section is unnecessary for (4). Use it only when comparing
the actual signer with a different process whose agreement
requires an upper bound on the sign count. Never add the same
cutoff loss twice.

Suppose first that at every sk the actual sign programs have an
[`AverageSign`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/SignAverageMoment.lean#L35-L41) model. Enlarge
D to cover each of the model domains. On H(h) the sign count in
compressions is bounded above by the model count on the restricted
table by `dominates` and [`eval_on_footprint`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/HonestQueryExtension.lean#L33-L48).
Restriction is uniform. At C = 94,561,149 the single event that
some message reaches C blocks therefore costs at most 2^−132 by
[`cutoff_union`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/SignAverageMoment.lean#L70-L101). We can
test the **actual** sign count. The modeled count need not be
computed by the machine or be invariant under later swaps.

Even the [sign field of the honest budget](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/CompressionBudgetCases.lean#L11-L36)
suffices if the block test is restricted to tables returning a key.
For this proof include on D the honest footprint at every key
and message. Let N(sk,m,h) be the actual sign blocks after a
successful keygen and zero on a keygen failure. This is precisely
[the honest charge](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/HonestSignCharge.lean#L9-L26), including
failed signatures. Apply `withRandomOracle_eager` on the common D
inside the message bind as in
[`budgetMoment_eager`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/HonestOracleEager.lean#L64-L80), then
[`blockPrice_eq` and `table_average`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/HonestCostTransfer.lean#L14-L65).
At each sk, with z = 2^(16/3744996), we obtain

    E_{m,h} z^N ≤ 2^16,
    Pr_h[∃ m, N ≥ c] ≤ 2^256 Pr_{m,h}[N ≥ c] ≤ 2^272 / z^c.        (5)

The first inequality on probabilities is pointwise union followed
by uniform averaging over all messages. It uses no per-message
moment hypothesis. A losing keygen contributes 1 to the moment and
has no winning branch in `after`. No freshness of the signing
oracle relative to the key or the table is assumed.

* At C, 4C = 101·3744996 and [`cutoff_price`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/b28dac0b42b19936a6a9ae9a7c5f9f62062ca118/src/HonestSignCutoff.lean#L17-L29)
  gives z^C = 2^404. The inclusive test also detects a stop
  charging exactly C before returning failure. If replay needs
  an uncut computation, prove that below C the output and trace
  agree with it. An implementation which can truncate before
  paying C needs its own argument.
* With the §1 top exclusion the sum using C is 1741/2^142.
  It fits two allowances of 2^−132, exceeding the single allowance
  in `top`. If the machine is uncapped and agreement is available
  throughout the larger range, one may instead use the analytic
  threshold C′ = ⌈203·3744996/8⌉ = 95,029,274. Then z^C′ ≥ 2^406
  and (5) costs at most 2^−134. The sum is now at most
  (717+256)/2^142 = 973/2^142 < 2^−132.
  This changes no machine limit and does not justify raising the
  threshold for an earlier physical stop.

## 6. Disposition of T4

* **Removed on this route.** The 2,754 `Service`, equality to
  `Bank.searchAttempt.retry`, its per-visit call majorant, and
  the resulting `LocalMatches`, `Links`, `Ready` and
  `excludedMean` obligations. For this top bound the long guarded
  copy, a short-body patch lemma, the old owner-fee comparison,
  `Retains` and `LocalPrice` of that auxiliary copy are unused.
  The sign filter is absent on the direct image route. Equation
  (1) and the equality in (2) replace the specialized ideal-mean
  step. This changes neither the contest's honest moment requirement
  nor the need to pay physical events in the security comparison.
* **Derived conditionally.** From the stated evidence come the key
  floor, the public key for the actual run, `low` including rejecting
  runs, the event-count inequality, the restricted-player result,
  and the completed event list. The exposure of the actual public
  key in a selected network still has to agree with the machine.
* **Still required.** Supply the actual key, top-miss, scan, visit,
  cycle, codec and output proofs. Match all installed coordinates,
  the joint law of masks, secret, coins and answers, and the
  selected rows including their consistency on physical reads.
  Prove the comparison from the observed law, the prices on that
  law, the retry and exceptional bounds, replay, and verifier
  descent through the final byte-binding step. Include the
  [remaining payment](Uniform2754WorkerThreeAdjusted.md) and
  account for all discarded mass once. These statements do not
  follow from a bound on the number of calls.
