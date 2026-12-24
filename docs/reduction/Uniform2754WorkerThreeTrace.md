# Paying for a sampled trace

**Paper result, 24 December.** In [Threshold (9)](Uniform2754WorkerThreeThreshold.md)
the bill can include ordinary input fees and completed groups of
predecessors while retaining the same schedule bounds. One needs
a single trace with the timing and accounting properties below.
The table is sampled uniformly **inside each exact class**. The
weights across classes are arbitrary, subject to the budget. The
proof for this mixture and for the changed reward is given here.
Neither extension is an invocation of an existing mixture theorem.

For the original key law the theorem on non-strong mass gives
**less than 0.024063 ppm**. This implies the required sampled
bound of **33.252044 ppm** whenever the comparison preserves or
discards mass within the original tiers. A more general transfer
test is in §2. [Sampling](Uniform2754WorkerThreeSampling.md) constructs
the joint law for the refreshed experiment and proves the
first line of (12) with b₀ = 0 for the dispatches specified
there. Replay of a concrete service, certification of positive
table cells and the price inputs remain open.

Use the reference revision
`63b993cc7d94999003015902f9c563049838c1c2`. In its `src`,
prefix `F/` means `Uniform2754Final`, `A/` means `Alias29Column`,
`D/` means `Uniform2754TransportBottomDriver`, and `O/` means
`D/Outer`. Append `.lean` to the stem. All numerical examples refer
to this published reference implementation and its price rules.
Their application to the 2,752 candidate would require an explicit
comparison with its installed experiment. The component weights,
joint masses π, extra input scores, policy and event cover below
are paper data. They would need to be supplied or defined to
state the full comparison in Lean.

## 1. Which traces enter the top?

The old `A/Screen` 18–46 takes `traces` for every k. Each
`A/Final.Charged` 25–32 gives a bound by one and, on the relevant
tier, an `A/Lift.Comparison` 19–23 for every permitted length
and row after retry subtraction. That includes witness data on
fixed lists. The old `A/Stopped` 31–51 takes a per-game infimum
before summation in `splitRisk`. Even just the inequalities
on common rows do not imply this. For two equal masses with
row costs (0,1) and (1,0), each common row has mean 1/2 and
the mean of the two minima is zero.

The receipts version `F/Messages21` 71–88 needs `Execution` at
all k,e,r,H and `F/Receipts21.Evidence` 47–64 at each supported
usable k. It goes through `F/Kept21.physicalNet` 50–80 and
`mean_gap_le` 82–94. In `F/Averaged.Comparison` 37–42, the
coin mean is already **inside** each per-key inequality. A
mean over the keys does not supply these hypotheses either.
The global version described in `TOP_OF_CHAIN.md` §10 replaces
`Evidence` by a mean, retaining the executions. See also
[Threshold §7](Uniform2754WorkerThreeThreshold.md) on the
part played by the receipts.

There is a shorter endpoint. Write u = 2^−127, n = Q−2 with
1 ≤ n ≤ 2^127, f = u/2, A = `allowanceAt n`,
β = 1+2^−80 and Cₙ = n(17·2^−256+4·2^−272).
Suppose the *actual* bridge is

    Pr(win) ≤ F + β (Eκ pay + Cₙ),       0 ≤ F ≤ 2u,             (1)

with `Laws κ g`. It suffices to have pay ≤ A on strong, ≤ 3A
on weak and ≤ 1 on unusable keys. This is exactly
`F/FixedLoss.mixed_horizon_fixed` 29–52, using `Refined.blend`
at 44. The pay can be the conditional **scheduled quote** with
missing usable contributions
set to zero, and one on unusable keys. See §7 for its construction.
Equation (1) allows this pay without any pointwise bound on a
key's installed reward.

For the reference experiment write L for the *unnormalized*
usable mean of the refreshed win probability with `saltPositions`
under κ. Thus L is Lwin in [Salt §7](Uniform2754WorkerThreeSalt.md)
and [Paid §6](Uniform2754WorkerThreePaid.md) at the same service,
opponent, horizon and refresh law. The integrand vanishes on
unusable keys. To derive the following inequality, specialize
`F/Eager21.experimentBound` 97–101 to the reference domain and
seed as in `F/Run21`. It bounds the experiment by the fixed
exclusion plus β times the mean ideal packet win probability.
Use `F/Fixed21.refreshedMean` 60–69 with the same packets and
salt positions. This replaces the latter mean by the original-key
mean of refreshed win probabilities. Split the mean on usability,
keeping L and bounding each other probability by one. This last
split is a paper step. Together they give

    Pr(win) ≤ 2^−132 + β (L + κ[unusable]).                        (2)

This uses the per-secret-key `LocalMatches` hypothesis. In
`Uniform2754ImagesKeptLazy.lean` 106–112 it says, for every
context, successful cached evaluation and reachable pick,
that calls of `localRun` are bounded by the bank count and
the entire optional retry stage agrees with evaluation. An average cannot
replace these quantifiers in that theorem. The predicate alone
also gives no agreement of signing words or verification.
An application using two fixed exclusions as in Assembly §3
must prove its own bridge with F = 2·2^−132. It cannot infer
agreement of its program from (2).

### What replaces replay receipts?

Here use main `d39282f78f88bb5b10b248af72bc118b908068d7`
and abbreviate `Uniform2754ImagesKept` by `I/`. There are two
separate interfaces.

**Service simulation survives unchanged.** Give an actual
`I/Cache.Service` (34–43). For every sk, c, v, a, p satisfying
the cached evaluation and pick premises of `I/Lazy.LocalMatches`,
write h = table c, d = z.localRun sk v a p and w for the indicated
`Bank.searchAttempt`. Prove both

    calls h d ≤ w.calls,   w.retry = retryOf (evalWithAnswerFn h d).

This is exactly the local field of `I/Cache.Links` (71–79) at
each c. By `I/Cache.retryOf` 67–69 and `Uniform2754CallsCensus`
90–92 the possible results are none, some owner, some first,
some second and some third. A query-free d has a constant result
for fixed sk,v,a,p, so would require w.retry constant across **all**
compatible contexts. `Uniform2754ImagesSearchAttempt.searchAttemptBound`
19–31 compares model attempts. `I/Lazy.root_fee` 93–98 supplies
the top field. Neither gives the local field.

The reference run uses `I/Machine.engine` (49) and
`I/Program.programs` (48–55). Its verifier fails on an invalid
unpack, otherwise makes the framed digest query and runs z.check,
including any further reads. An application must relate the
submitted keygen, signing and verification programs to this
service with the same observations and win test, or budget the
discrepancy. The retry equality has no such consequence.

**Receipt fields and the direct route.** The following comparison
uses `F/Messages21` 75–88, `F/Receipts21.Evidence` 47–64,
`O/PhysicalKeptExecution.Execution` 51–65 and
`O/PhysicalReceipts.Receipts` 33–41. Equations (6), (8)–(10)
and (12) below replace the per-key construction.

| Reference field | What the sampled proof must still establish |
|---|---|
| `Execution.sk, oracle, keep` and `Evidence.seed, data, keep, hs, ho, hk` | The joint draw in (12) must represent the actual installed wins, key, oracle answers and retained events it counts. Preserve their dependence through all reads, including verification. The six fields in `Evidence` factor them over starts and split tables for `O/PhysicalKeptMeasured.actual` 56–61. The direct proof does not call `actual`. It needs the correct marginal and score comparison, with omitted mass paid, without demanding those particular factorizations on every supported fiber. |
| `Execution.valid, compare` | Supply the replay comparison for (12), including first differences, agreeing wins, Late and retry. A proof invoking the retained adapter still owes its validity and coupled comparison. A direct proof may instead cover the score in mean. |
| `Evidence.I, J, finite, μ, slots` and `Receipts.prefixData` | Supply actual weights, conditional uniformity, independent draws and adapted prefixes as in §§2–5. There is no need to realize them as those slot types. |
| `Evidence.paid` and `Receipts.actual, clean, game, remains, one, classified, covers` | Replace the whole transport bound by (12). Its first inequality compares L to the score. Its second pays the score by the meter and exceptions. No per-key kept award, seven-way Single/Double split or pointwise slot cover is consumed. All residual probability must still fit b₀+b₁. |

These are sufficient conditions for the direct conclusion. They
do not construct `Evidence` or instantiate `fundedMessages21`.
Using the old transport theorem would require its original fields.

## 2. Original and sampled tier weights

Fix z and its opponent. Use

    D₀ = book ∪ InstallGame.domain (candidateRun z) opponent,
    κ  = original D₀,               k : RunKey z opponent,
    g  = fixedFailures z opponent.

`F/Run21` 52, `F/Canonical21` 67, `A/Reseed` 15–19 and
`A/Contest` 35–36 define this draw. A key here is the pair of
a uniform secret key and an independent uniform function on
the finite domain D₀ with 256-bit answers. Use the entire
pair with its original probability, before any win filter. The map g takes
the four finite sets selected by `exactCut` on this draw
(`A/FamilyCut` 34–42 and `F/Fixed21` 79–81).

The finite tests of `MomentKeyMass.lean` 12–22 in the order
leaf, branch, suffix, top are

| predicate | componentwise upper bounds |
|---|---|
| strong | (614407, 82, 2, 0) |
| usable | (614407, 145, 12, 5) |
| weak here | usable and not strong |
| unusable | not usable |

Thus all classifications are fixed by g(k), before running
the player. Strong implies usable. Put s = κ[strong],
w = κ[weak], b = κ[unusable]. The entire key law has mass
one, so s+w+b = 1.

**Bound already available.** Use `Alias29.Shortage.Keys.laws`
in `A/KeyLaws` 40–43 with keys κ, lower k = pure k and both
failure maps g. Binding pure preserves the law and a supported
output of pure k is k. `fixedForest` proves the remaining input.
This is the specialization in `F/Fixed21` 103–110 and
`F/Run21` 96–97. `Alias29ExternalRefined.lean` 68–70
(`Refined.strongRatio`, proof through 90) bounds the mass of **all** non-strong
keys. `MomentKeyMass.lean` 73–74 (`usableMass`) bounds the
mass of unusable keys. Consequently

    w ≤ w+b ≤ α = Refined.massBound,       b ≤ 2^−160.           (3)

The first bound is immediate by inclusion. No measurement of
the original service is needed. The value of α is exactly the
sum of the reciprocals of

    38392616748860268407734417364316382778044350607805303,
    2399387541375969957, 12364470614, 41698711.

In millionths this is 0.024062433544 rounded down to twelve
places. The ratio (33.252044·10^−6)/α is 1381.906943 rounded
down to six places. The script compares the exact fraction to the numerator
and denominator in `massBound`.

**Sampled weights.** Let J be any finite list of component
indices with nonnegative real weights ωⱼ summing to at most
one. Each j uses exactly one of the strong or weak schedules
of §3. Define

    mStrong = mS = Σ_{j tagged strong} ωⱼ,
    mWeak   = mW = Σ_{j tagged weak}   ωⱼ.

These quantities concern the games actually charged. There
need not even be a key inside j. On this general statement
`strongRatio` has **no automatic application** to mW.

Here is a sufficient transfer proof. Exhibit nonnegative
numbers π(k,j) with column sums ωⱼ and row sums ≤ κ(k).
For example take the masses of the original key AND assigned
class under a joint experiment, omitting unused outcomes.
Randomized splitting is allowed. Assigned mass can be read
off from a sampler by multiplying κ(k) by its conditional
assignment probability, setting the row to zero at null keys.
No conditioning of the table on k is needed. If only strong
keys go to strong games and only weak keys to weak games, then

    mS = Σ_{strong k} Σ_{strong j} π(k,j) ≤ s,
    mW = Σ_{weak k}   Σ_{weak j}   π(k,j) ≤ w.                    (4)

More generally let δ be the total mass sent from strong keys
to weak games. The contribution from all other rows is ≤ w+b
by the same summation. Thus mW ≤ α+δ. Up to 33.227981566 ppm
of reassignment suffices to stay below 33.252044 ppm. Even row
sums bounded by 1381·κ(k) on non-strong keys suffice at δ = 0
if total mass is still ≤ 1. With only normalization on usability,
weak mass is w/(1−b) ≤ α/(1−2^−160). Arbitrary additional
conditioning needs a bound on the changed weights. For example
conditioning a mass α entirely inside a subpopulation of mass
1000α would give one thousandth, far above the allowed fraction.

The transfer calculation is separate from the product law below.
In particular k itself contains a table. Retaining k as a
label while disintegrating that same table may destroy the
required conditional uniformity. Forget k after taking the
column sums unless the product law also holds given k.

## 3. Exact class and law, including arbitrary outer weights

Assume `fit : Fits room`, `ok : 0 ≤ room + Draw2754.gain`
and 1 ≤ n ≤ 2^127 as in `F/Schedule` 23–24 with q = n.
Choose once the permitted length and row from `strongSchedule`
31–34 and the row at length 2^40 from `weakSchedule` 55–59.
In the latter take the retry exponent zero, which removes the
additional term and satisfies its bound of 2^41.
At strong j supply a reference `Spec` and use its game G. At
weak j supply a usable failure pattern with proof h₀ and an input
v₀, and use `Wide.Scan2754.game (Wide.data h₀) v₀`. In each
case require `G.oth = pure false`. These choices must actually
be available for the components counted in §2.

For j of positive weight fix a network v, an exterior
representative R and a complete mask K on Place. Take the laws

* ρ of r from `tab (fun (_ : Message) => (config G).r0Dist)`,
* η of H from `tab (fun (_ : Salt × Message) => dd)` with
  `𝒮[accDist (config G)] = 𝒮[dd]`,
* τ of d from `fair n` on tapes of n independent 256-bit words.

Use dd equal to `accDist (config G)` if desired. The equality
required at `D/Visible` 57–62 is an equality preserving
expectations. See `ev_congr_S` in
`ShrincsGolfCandidate/Bgs4/Ext2899/EarlyFresh2899` 45 and its
use in `A/KeyLaws` 24.
Equal supports alone would not ensure that. `D/Fair` 24–30
assigns equal weight to all functions on Fin n. The head and
tail bijection gives weight 2^−256 times the corresponding
shorter tape weight. This proves independence even when a
cache hit discards an entry.

Write z = `v.observed Q G r H` and t = `v.cells G r H`.
Use the nonempty set

    Sⱼ = accepted R z t K
       = { T | (∀ x, ¬LocalKey x → T x = R x)
                 and (∀ p, T ∈ bits z t p ↔ K p) }.             (5)

This is `Uniform2754TransportEnvironment.lean` 9–13,
`O/ServiceActual` 65 and `O/ServiceNormalized` 37,65.
`O/MeterStamp.seen_same` 37–38 makes (5) independent of
r,H. When v comes from `x.select R K` for the reference
dispatch, `O/MeterDispatch.exact_mask` 48–53 identifies the
same set with `chunk x.status R K`. In particular failure
positions are fixed too.

**Hypothesis on the joint draw.** After marginalizing any
extra randomness, its mass function is exactly

    μ(j,T,r,H,d) =
      ωⱼ · [T ∈ Sⱼ]/|Sⱼ| · ρⱼ(r) · ηⱼ(H) · τ(d).                  (6)

A sampler may use a cemetery outcome for missing mass,
with payoff zero. Use zero outside the listed components,
and skip all zero-weight or empty null components before
division. The equations apply to subprobabilities as well,
using actual output masses throughout. No choice of G, v,
R or K from the later tape, digest results or wins is justified
by these equations. Indices with overlapping sets of tables
are distinct outcomes in (6).

**Proof of the averaging rule.** Let X be any finite
nonnegative score on the displayed coordinates. For each
output y of a finite `ProbComp` draw, use
X(Y) = Σ_y [Y=y] X(y). Taking expectations gives the sum of
X(y) times the output masses. This follows as well by expanding
the defining expected value as a sum over outputs and using
`tsum_fintype`. The contribution at a failure is zero. For
a uniform draw on the subtype S, the indicator of each member
has mean 1/|S| by `probOutput_uniformSample`. Composing with
the subtype inclusion gives that mass at each T in S and zero
elsewhere. For bind, sum the output mass of the second draw
times that of the first over all first outcomes, by
`probOutput_bind_eq_tsum`. For example see the finite expansion
in `A/SaltSwap` 44. Applying this successively to independent
draws after j proves (6) for the stated sampler. Conversely
for an existing sampler it suffices to check (6) on singleton
tests. No uniformity of the preimages of an arbitrary map
is implied.

Thus, writing 𝔼 for the unnormalized integral,

    𝔼 X = Σⱼ ωⱼ Σ_{r,H,d} ρⱼ(r) ηⱼ(H) τ(d)
                    · (Σ_{T ∈ Sⱼ} X(j,T,r,H,d))/|Sⱼ|
        = Σⱼ (ωⱼ/|Sⱼ|) Σ_{T ∈ Sⱼ}
                    E_{r,H,d} X(j,T,r,H,d).                     (7)

In the first equality gather terms with the same j,r,H,d.
In the second, interchange finite sums using the same Sⱼ for
every r,H,d. Thus *any* estimate on each exact class at fixed
r,H,d can be applied before the first outer sum. For nonnegative
conditional scores from additional randomness, take their
conditional means first. At a null atom set that mean to zero.
For an event or bounded score used only on the left it is
also sufficient to have domination by a measure of the form
(6), provided the whole ensuing bill is evaluated under (6).

This last linearity argument is the extra mixture step.
There is no use of a uniform law on all tables or of a count
`|chunk|/|Table|` for ωⱼ. Marginals alone do not suffice. For
two tables and two tapes take the joint mass matrix with
diagonal 3/8 and off-diagonal 1/8. Both marginals are uniform
and the support is full. At either fixed tape the uniform
mean of the diagonal indicator is 1/2, but its actual mean
is 3/4. The example concerns only laws of finite sets.

### A way to certify (6) without sampling a new table

Let an arbitrary prior supply an exterior and control index
i with mass νᵢ. Conditional on it let a finite weighted source
map to tables T. Write pᵢ(T) for the *sum* of the source
masses mapping to T after conditioning on i. Take a fixed
dispatch for i, representative Rᵢ and mask function status.
Assume support in `surroundings Rᵢ`. Record the *entire*
status(T) as K. Choose the network by the dispatch. Assume
r,H,d have their specified product law conditional on the
recorded i,K,T. This last assertion must still be checked
if a random source was shared.

Suppose pᵢ(T) is constant on each nonempty
Sᵢₖ = `chunk status Rᵢ K`, with value pᵢₖ. This follows, for
example, from a weight-preserving bijection of the two source
fibres for each pair of tables there. Uniform ambient T is
another special case. Then take

    j = (i,K),           ωⱼ = νᵢ |Sᵢₖ| pᵢₖ.

Indeed T determines K, so for each i the chunks partition
its ambient set. Summing ω over K therefore gives νᵢ times
the total conditional table mass, at most νᵢ. At one T in
the chunk the mass is νᵢ pᵢₖ = ωⱼ/|Sᵢₖ|. Multiplication by
the conditional product law proves (6) by `exact_mask`.
A retention probability depending just on i,K multiplies
ωⱼ by that same probability. T-dependent retention requires
checking the resulting fibre sums again. Equivalently, if
r,H,d are already sampled, verify the fibre masses at fixed
i,K,r,H,d, then verify the product marginal of those draws
given i,K. This calculation permits nonuniform exteriors and
masks, even from a sampler with no ambient uniform table.

The converse for a fixed choice of j follows by summing
(6) over the other draws of total mass one. Each T in the
class must have mass ωⱼ/|Sⱼ|. Thus a source proving only
the right support has a further obligation. The reference
`O/ServiceCover.global_bound` 64–78 and
`O/ServiceTotal.priced` 64–74 assemble a particular uniform
ambient mean. There is no derivation here of (6) from those
theorems alone.

## 4. The extended invoice

For the data of §3 use the following objects on the draw (6).

* ℓ is `O/ServicePrice.loss` and pᵢ is `O/ServicePrice.price`
  at z,t,d with *one* fixed blank table `Network.baseTable`
  (`O/MeterPayable` 36). See `O/ServicePrice` 34–35 and 69–71.
* P is the single old premium of `O/ServiceSignal` 38–39 with
  tag `v.tag Q G r H`. It is the indicator of tag or any old
  mark. Let I be P joined by **union** to extra ordinary and
  timely grouped output events. This is still one indicator.
* Let Hᵢ be a nonnegative input score on tick i. It may depend
  on hidden data. Write H₊ = Σᵢ Hᵢ. These scores are distinct
  from the digest table H. Keep retry, Late and other
  separately funded exceptions outside H₊.

The following hypotheses express the required connection to
the sampled trace. They are separate from class uniformity.

1. At fixed j,T every d has the player of
   `a.driver T Q d` for a = `v.machine n T`, and we use the
   corresponding chronological observations defined in §5.
   At each live tick select a fee aᵢ ≥ 0 and, on ordinary
   steps, an output predicate on the next tape word. Use
   only j,T, earlier observations and tape words, and the
   current observation **before** its answer. The current
   predicate may test the current word. Next-step memory can
   record it even if that word was discarded. No dependence
   on future data or on the hidden portion of the reader state
   is allowed. Set the fee to zero and predicate to false on
   absent ticks. Let B be the union of the selected output
   predicates. The computed fee and B are passive. They do
   not change the service, player or stopping rule.
2. On the eager draw, the union I implies
   `signal G terminalCore` or B, and

       𝔼 H₊ + 𝔼 Σᵢ pᵢ ≤ 𝔼 Σᵢ aᵢ.                              (8)

   A sufficient test is to assign input amounts hᵢ ≥ 0 with
   𝔼 H₊ ≤ 𝔼 Σᵢ hᵢ and pᵢ+hᵢ ≤ aᵢ. This allows hidden-match
   probabilities to be evaluated on a different partition
   from the one used for ℓ. For example partition by the
   authorized released prefix at each i. On each atom require
   that the sum of input scores, weighted by the original
   masses on that atom, is at most the corresponding sum of
   hᵢ. Sum over the partition, then i. No assertion conditional
   on all past guesses having failed is needed.
3. On every prefix in the **list** calculation of §5, apply
   the policy of item 1 with the same code. A framed hash or
   sign takes one position with no fee or extra output test.
   For an ordinary step let e be the available number of saved
   predecessors. Pick an integer k between 0 and e+1,
   consuming k positions including the current position when
   k > 0. Update e to e+1−k. Initially e = 0. The fee a and
   conditional probability b′ of the predicate on one fresh
   word obey, with c = `Alt131.c`,

       0 ≤ a ≤ kf,        a+b′ ≤ kf + 1−(1−c+f)^k.                (9)

   The update and the chosen k must be possible on all these
   prefixes. In particular k = 0 saves one position with
   zero fee and no positive-probability hit. A k of one uses
   the usual a ≤ f and a+b′ ≤ c. For k = 2 or 3 demand the
   k−1 specified earlier positions if the group semantics
   requires them. For those groups it suffices to check a = 0 and
   b′ ≤ 1−(1−c)^k, as proved below.

Define qⱼ(T,d) as the quote in `F/Schedule` 26–28 of this
driver and game at the tier's fixed length and row. Then

    𝔼 (ℓ + H₊ + I)
       ≤ 𝔼 (Σᵢ aᵢ + I)
       ≤ Σⱼ (ωⱼ/|Sⱼ|) Σ_{T ∈ Sⱼ} E_d qⱼ(T,d)
       ≤ (mS+3mW) A.                                              (10)

Here the displayed middle sum integrates d on its own full
tape law. That term need not draw r or H.

**First inequality.** At fixed j,r,H,d, apply
`O/ServicePrice.charge` 69–71 to **all** T in (5) with
the specified blank. It gives Σ_T ℓ / |Sⱼ| ≤ Σ_T Σᵢ pᵢ / |Sⱼ|.
The first equality of (7) now gives 𝔼 ℓ ≤ 𝔼 Σᵢ pᵢ. Add (8)
and carry I unchanged. The local price can be incurred even
on a nonwinning or already marked execution. Deleting those
terms before the use of `charge` would require a new theorem.

**Last inequality.** The strong schedule applies to the actual
driver for each T,d, including all player choices compiled
into the component. The weak schedule uses retry exponent
zero, so its added term 1−tries^0 vanishes. Thus each quote
is bounded by A or 3A respectively. Average with the displayed
weights. This argument chooses one row per tier before the
averages. It uses no optimal row selected from later observations.

## 5. Proof of the middle inequality in (10)

Fix j,T. Suppress them below. Use the same length and row on
both sides. The reference `Engine.invoice` and `reader_bound`
use the original `Meter.reward`. We prove the changed statement
at the more general interface of `D/Visible` and `D/Lists`.

### Form the reward

For fixed d define a `Reader.Reward` on a terminal core y.
Use `O/MeterPosted.revised` 41–46 on y with our engine's
channel at d, tree and gauge. This yields n optional
observations, one per tick. Scan them in order using the
policy in §4 and d. Return B as `hit` and Σᵢ aᵢ as `fee`.
Both are functions of this core at fixed j,T,d. Ignoring
`otherBad` leaves the digest and signing lookups unchanged,
as in `O/MeterPosted` 62–65. Extend the policy to other
prefixes, for instance by a permanent zero-fee, no-hit mode
on any prefix where it has no rule. The choice to enter
that mode must itself be made on the prefix.

On the eager run this is the desired sequence of observations.
Indeed, `D/Capped.ending` 59–61 is the first component of
`erun` in `Reader.tables`. `O/MeterPayable.capped` 41–42
gives safety and `O/MeterIssue.wired` 63–71 gives the route.
`O/MeterEvaluation.eval_at` 37–49 then identifies each
recovered observation with the actual snapshot, including
the release state supplied by the run. In this network its
release domain is `Empty × Coord`. The equality uses
`D/RecoveredStates.states_from_terminal` 41–49 and
`O/MeterRoute.runs` 59–66. It applies to ordinary, repeated,
framed and signing requests. Since the scan starts with the
same memory and sees equal observations at each index, its
decisions agree by induction. §4 item 2 therefore gives

    Σᵢ aᵢ + I ≤ Reader.readout G reward_d terminalCore.

To include the original P, `O/MeterStamp.tagged` 43–45 carries
its tag from length 2^40 to the permitted length, and
`O/MeterEvaluation.tick_mark` 55–58 carries the old marks
to the recovered observations. The new tests must include
those marks or prove the required union inclusion another way.

### Move to fixed lists

`D/Visible` 41–62 and `A/Visible.visibleEV` 14 onward allow
the *entire* readout, including the additive fee, in the
transfer to the list experiment. For each d the reader
uses the driver at d. `D/Visible.output_point` 65–85 replaces
the signal in its union by `seenMain` at the cost of the
actual `leave`. There is only one leave. In particular a
hit does not cause the additive fee to disappear.

By `D/Lists.averaged` 63–65 the remaining obligation is
`FixedLists` 19–22. For every b,e₀ of the specified lengths,
write C* = b ++ e₀, x = `price G C*`, rₓ = 1−x+f. We must
bound the expectation, over fair d and the list run of
its player, of

    Σᵢ aᵢ + [B or seenMain at the end]

by `Stopped.cost x n`. Here x is constant for the lists.
`Alias29External.lean` 43–50 gives f ≤ c ≤ x ≤ 1 and
the digest rate inequality. No assumption of independence
of the terminal flag and the tape is made.

For **each** terminal list state the observations used in
the scan are exactly the list `prefixOf` padded by absent
observations. To see this, combine `D/Segment.public_prefix`
48–55 and `D/RecoveredStates.states_eq` 29–31, as in
`O/MeterPosted.active_eq` 47–59. Thus one may apply
the recursions `path_hash`, `path_other` and `path_sign`
(`D/LivePath` 29, 46, 56) for `path` (23) to our terminal function
of the whole list. In particular `front` prepends exactly one observation.
On a fixed head word an induction splitting the scan after
that observation gives its fee plus the tail function with
updated memory, prior hit bit and unused tape. This permits
fees and predicates depending on earlier observations, with
no new field in the terminal core.

### Induction at a fixed pair of lists

Use t remaining ticks, e saved positions, N = t+e, and D
the event of an earlier selected hit or current `seenMain`.
Starting with an arbitrary reachable prefix, the expected
future fee plus the terminal indicator is at most

    R(N,D) = N f + 1 − rₓ^N + rₓ^N [D].                         (11)

This is `D/LiveReserve` 38–46 with a changed **index**. It is
B(l,s) in [Salt (2)](Uniform2754WorkerThreeSalt.md) at l=N, s=[D]
and the same price x. At x=c, N=n and D false it is B(n) in
[Threshold §6](Uniform2754WorkerThreeThreshold.md). The induction is on t, since saving a position
does not decrease N. At t = 0, a completed tree, or an
exhausted sign lifetime with a sign next, `run` returns the
current state and the remaining prefix is empty. The indicator
is at most R(N,D), also when some positions go unused.
These are the stopping branches in `O/MeterBound` 90–132.

To justify the one-step recursion, use the product decomposition
of d in §3 and `path_hash`, `path_sign` and `path_other`
in `D/LivePath`. For each fixed head word the channel fields
at this history are independent of the tail by
`O/MeterFlow.in_time` 53–56 and `D/LiveTimed.Timed.agree` 42–45.
Each next history has one extra event, so the same fact
holds after fixing the head (`tail_timed` 60 onward).
The list transition kernel at the current prompt is the
one given by the path equation. Interchange the remaining
finite tape sum with its expectation. The continuation
therefore has a fresh tail even if the answer and next
memory depend on the head. This is the use of timing in
the induction. Fixing the whole tape while bounding a
fresh-word event would not be justified.

* **Framed hash or signing.** No extra fee, hit or change
  in e. Use `D/LiveMove.digest_move` 46–64 at index
  (t−1)+e. Its hypothesis `price_ok` when the current state is unseen
  is that the expected next `phi` is ≤ x. This follows for
  the framed step from `hqStep_phi_le`, `unseen` and
  `rates` as in `O/MeterMove` 119–128. For a sign,
  `signStep_phi_le` and `unseen` give zero as in
  `O/MeterBound` 50–59. The two step estimates are in
  `ShrincsGolfCandidate/Bgs4/Ext2899/BlindGameR97` 246 and 289,
  and `unseen` is in `RootMainRate` 54. Apply the induction bound in each
  continuation. The transition is averaged here. The future
  digest table is not fixed in this calculation.
* **Ordinary step.** The list state is unchanged by
  `Stopped.silent` (`A/HiddenCarry` 35), using the assumption
  `G.oth = pure false` from §3 as in `O/MeterBound` 80–86.
  The new index is N−k, with
  0 ≤ k ≤ e+1 ≤ N. If D holds then the fee at most kf
  and the full reserve 1+(N−k)f suffice. Otherwise put
  v = rₓ^(N−k). The next reserve costs at most
  (N−k)f+1−v+v b′ on average. For the step itself use

      a+v b′ = (1−v)a + v(a+b′)
             ≤ kf + v(1−rₓ^k),

  because 0 ≤ v ≤ 1 and 0 ≤ rₓ ≤ 1−c+f ≤ 1.
  Adding proves (11). For the advertised grouped rule,
  put y = 1−c. For k ≥ 1 the difference
  (y+f)^k−y^k equals f times the sum of k products of
  factors in [0,1], hence is at most kf. This gives
  1−y^k ≤ kf+1−(y+f)^k. A reservation with k = 0
  just carries the same reserve forward.

Initially e = 0, no hit has occurred, and `initSt` is unseen.
Thus (11) is nf+1−rₓ^n, exactly `A/Stopped.cost` 12.
This proves `FixedLists`. Applying `D/Lists.averaged` now gives
the fair mean of `Reader.posted`. By `D/Lists` 45–61 and
`O/MeterQuote` 33–39 this is the quote qⱼ(T,d) averaged over
d, including leave at the actual early length. Use the second
equality of (7) to conclude the middle inequality of (10).

## 6. Which debits coexist on the reference path?

Here are two local facts that allow **substitution** in (8).
They concern the actual snapshot used to define pᵢ. For a
different compiler one must establish the same properties.

**The local fee is zero at a parsed quarter or owner.**
A positive pᵢ gives a place with a live probe by
`O/PositionRate` 35–36 and `O/PositionTrace` 36–43,62–63.
Apply `O/ServiceFamily.freeze` 45 onward as in
`O/MeterPhysical.flat_bound` 71–81. The test in the probe
has address the request of the synchronized snapshot.
Indeed `D/Charges.tests` 65–68 expands to `D/Adaptive.action`
23–24 and `D/Public.action` 50–51. Its view takes exactly
that request at the original labels. `O/ServiceClear.recreate`
73–78 equates the session to the physical snapshot, the
same substitution as in `O/MeterPhysical.probe_lives` 60–70.
For **any** exclusion set and release vector,
`D/Joint.live` 11–12 requires a present `firstOperand`.
`D/Parse.classify` 61–67 returns none at a quarter and
at an owner. This is a contradiction. Use the actual
`RequestView.parse` of the entire address. At a represented
packet `parse_eq` 29 onward agrees with its form. For
an unrepresented address line 27 defaults to a quarter
and `Outside` also gives zero directly.

**The old output test is absent at an owner.** A present
`atQuery` in `O/ServiceMark` 34–39 requires a layout target.
By `D/Target` 64–73 this gives an output o with
`place (RequestView.parse address) = place (w.read o)`.
`Uniform2754TransportQueueSiteWire.lean` 64–74 lists every
output. Its read is a quarter, unary or half. None can be
an owner since `D/Target.place` 10–14 preserves the
constructor. At a quarter the same reasoning permits the
nonce target, so keep its mark. At a cache hit
`O/ServiceMark.nextLabel` 40–43 gives none. **That cache
fact alone says nothing about pᵢ.** On an uncached read
recovered from a stored local answer, the original mark can
still test an unused tape word. Keep the test. Its mean at
one fixed target is at most m by `O/ServiceMark.targetRate`
55–64. On `Outside` requests use `O/MeterPhysical` 35–48
and 71–81 for the old target and fee. In particular signs
and frames are outside by `D/LiveTimed` 101,117.

These facts let us implement the following mathematical
policy when the additional tests have the indicated meanings.
Use the actual request at the recovered observation. At
ordinary local unary or half requests allow the existing
ceiling even on repeats. At a local quarter in the intended
missing-input case substitute m for that ceiling and retain
the target test. At an owner the old two terms vanish.
On outside requests the policy can select one external row.
On prefixes with no justified extra test one may retain the
old invoice. The policy must be decided on the prefix in
§4. If two proposed decoders claim the same address, prove
the joint bound or resolve the interpretation before charging.

### Arithmetic and conditions for the rows

Set

    m = ceil(2^64/131)/2^185,        p* = m/(1−24m),
    C = 1/(131·2^121)+2^−185,       V = 1/(135·2^121)+2^−185,
    M = 2C,                         P₀ = 131·2^121−33.

Here p* is `Probe.ceiling` and c = (2^59+131)/(131·2^179).
See `Uniform2754Menu.lean` 92–99, `D/Probe` 15,
`Alt131.lean` 102–107 and `Alias29JointWord.lean` 14.
The following are alternative **total** bounds per ordinary
tick. The table gives upper bounds on fees and output
probabilities. The input and output interpretations for
extra rows must still be established by the application.

| use | a | b′ |
|---|---:|---:|
| no debit, proved free | 0 | 0 |
| local ring | p* | m |
| quarter substitution | m | m |
| owner root or upper merge with the old terms absent | 0 | 2m |
| matching output or single tip | 0 | M |
| one selector offer | 0 | 128070/2^144 |
| eligible half, including salt | f | 0 |
| guard | f | V |
| wide to ordinary | V | C |
| ordinary chain or pair | C | C |
| field start | 1/P₀ | C |

In each case a ≤ f and a+b′ ≤ c by the exact arithmetic in
the companion script. In particular m ≤ p*, while p*+m > f,
so the two input fees at a quarter could not simply be
added. The salt input proof can use the bound in
[Salt §8](Uniform2754WorkerThreeSalt.md)
when the low label is detached and independent as required there.
A field-start charge presupposes the release and interpolation
bound before charging 1/P₀. A selector needs the single
rank and carry count. No assertion about a hidden input is
obtained by conditioning on the complete fixed T used for
the output calculation.

For a timely double or triple use

    b₂ = 2M,      b₃ = (1+2^−129)/floor(2^128/5).

`A/Stage` 11–21, `A/Raw` 47 and `A/Public` 11–13 give the
rates and their comparison with 1−(1−c)^k. The arithmetic
is also checked independently below. To use them, reserve
only fresh, uncharged predecessors. Store each by its
typed successor address. At the first fresh final choose
the earliest available complete path by a fixed order
before drawing the answer. Spend its one predecessor for
a double, or both linked predecessors for a triple,
removing those positions from availability. Distinct typed
stages require distinct occurrences. A predecessor with a
unique possible successor can be needed by only its first
fresh successor, since all later occurrences of that same
address are repeats. In a triple apply this first to the
middle-to-final link, then to the first-to-middle link.
This proves disjointness when the successor and freshness
properties hold for the shared cache. Equal answer words
do not by themselves identify predecessor positions.

If no timely path exists, spend just the current position
without its grouped hit and retain the Late record outside
the reserve. Ignoring the grouped hit here is sound for
the installed estimate **only if** the premature cases are
covered separately. The grouped argument does not price
an invalid splice, a hidden repeat, or a late predecessor.
A concrete instance using seven-index and Late estimates must
prove the partition and expected cost once, including verifier reads.

## 7. Exact bridge and the remaining work

Let X ∈ [0,1] be a sampled score, allowing extra randomness
as in (7). For the reference top it suffices to prove

    L ≤ 𝔼 X + b₀,
    𝔼 X ≤ 𝔼 (ℓ + H₊ + I) + b₁,                                 (12)
    b₀,b₁ ≥ 0,    b₀+b₁ ≤ ((n+2)u−2^−132)/β − 2^−160
                              − (mS+3mW) A.

Indeed (10), (3) and (2) in that order give Pr(win) ≤ Q u.
The first line can be obtained from a joint draw covering
all but b₀ of the usable installed mass with the indicated
sampled marginal. For the second it is enough to bound
𝔼 [X · [ℓ=0 and I=0]] by 𝔼 H₊ + b₁, since ℓ and I are bits
(`O/PositionAdaptive` 41 and the definition of I).
Neither line is a claim of per-key trace domination.

**When (4) applies and b₀+b₁ ≤ Cₙ**, write
q̄ⱼ = Σ_{T ∈ Sⱼ} E_d qⱼ(T,d) / |Sⱼ|. On a usable positive
mass key take

    pay(k) = Σⱼ π(k,j) q̄ⱼ / κ(k).

Set pay to zero on usable null keys and to one on unusable
keys. Nonnegativity follows from `O/MeterQuote` 35–39.
A strong key receives at most A and a weak key at most 3A
by the row-sum constraint and the schedule bounds. Summing
gives Eκ pay = b + Σⱼ ωⱼ q̄ⱼ since unusable rows assigned
nothing and the column sums are exact. Consequently (12)'s
first two lines and (10) supply (1) with F = 2^−132 via (2).
For the Assembly variant use its own proved bridge with
its two exclusions. This constructs precisely the per-key
**pay** needed in `mixed_horizon_fixed` from a single mean
comparison. There is no claim to produce `Charged` or
`Evidence`.

**Numerical check for more general weights.** Assume
mS+mW ≤ 1 and mW ≤ 0.000033252044. The following slightly
stronger budget check also covers a common inflation in
the older written trace argument. Put γ = 1+2^−42. For
all these weights the entire bound

    F + B { (mS + 3mW) A + 2^−160 + 2^−348 + Cₙ } ≤ Q u          (13)

holds for 0 ≤ F ≤ 2·2^−132 and 0 ≤ B ≤ γ. This includes
B = β. It also includes the numerical product

    β / ((1−131/2^64)^21549 · (1−2^−128)).

The latter arithmetic comparison does not prove a measure
transfer with that factor. In particular no reversal of
the fibre argument in `SKELETON.md` is needed for (12).

For (13), by Threshold §6, A/(nu) is 0.99 for 1 ≤ n < 100
and otherwise λ minus a positive intercept divided by n.
The script recomputes λ and proves λ < 0.999933500334.
The coefficient of nu is bounded by

    γ ((1+2·0.000033252044) · 0.999933500334 + perAction/u)
       < 1 − 0.00000000000027226.

The fixed part 2·2^−132 + γ (2^−160 + 2^−348) is less than
2u. Adding gives (13). With the reference F and β, (13)
in particular justifies b₀+b₁ ≤ Cₙ as a sufficient budget
for (12). A weighted proof with reassignment may use this
calculation directly. It should not use the conditional
pay formula to pass a weak quote off as a strong one.

### What remains for a concrete application

* Use [Sampling §§2–4](Uniform2754WorkerThreeSampling.md)
  for (6), the installed marginal in (12) and the tier estimate
  when the dispatch is fixed by the specified early data.
  Check the separate leaf-label condition of Sampling §5 if
  needed for replay. For a different sampling order establish
  all three properties again after class selection.
* Construct the driver and prove its observations implement
  the intended physical readings. Check the treatment of
  all colliding encodings, first visits, persistent replies,
  verifier and signing prefixes, including any omitted
  length or truncation event. For a changed network prove
  the corresponding safety, timing, recovery, local price
  and digest statements before using this result.
* Establish (8) on the hidden-input partitions and (9) on
  list prefixes including the extra output targets. Prove
  the actual first-difference and agreeing-win cover in
  (12), including the grouped successor and Late rules.
  If using an exception estimate and short retries, prove
  their means fit the single Cₙ and account for every residual.
  No claim of zero residual is made here.
* Supply the actual schedule fit and room, the local call
  and retry comparisons for (2), and any additional
  implementation hypotheses of the desired top theorem.

## 8. Referee checks

Verify the equality of the entire mask in (5) and the
singleton masses in (6). Keep the key transfer (4) separate
from the table law. In (10), apply `charge` before restricting
to any winning subevent. Check both recoveries in §5, one
from the eager terminal state and one for the list prefix.
Keep the fee when a flag is true, the actual leave on each
path and the saved positions in the index of the digest
step. Check that the ordinary policy deciding the current
test cannot see its tape word. On a quarter inspect the
output target even when the local fee vanishes.

Run `python3 -IB scripts/Uniform2754WorkerThreeTrace.py` in
this directory. See the [companion script](scripts/Uniform2754WorkerThreeTrace.py).
Python 3.11 and 3.14 agree with stdout SHA-256
`6b9b3502ed0261d2afa47ffcbfc86ab6b95f5c50b138745fb304f5d05506b1db`.

For (4) the script enumerates all assignments of individual units
to strong, weak or omitted outcomes for four triples of key counts.
It then asks which column totals can be reached with matching
tiers and, without that restriction, how much strong-to-weak flow
is forced. Of 204 targets, 116 are infeasible even with reassignment
and 28 require positive strong-to-weak flow. It also checks the
actual weak threshold just below, at and just above equality.

The program verifies the published mass arithmetic, the slope bound,
eleven ordinary and two grouped rates and a 40-atom example of (7).
It also evaluates the worst continuation in a finite abstract
reserve model for up to nine remaining ticks, four choices
of x and both hit states, checking 5552 transitions and
eight additional accounting inequalities. The model
includes abstract actions attaining the reserve so the
test also checks equality at zero saved positions. These
are checks on the calculation. The proofs for all horizons
and arbitrary weights are above. The program takes no
service as input.
