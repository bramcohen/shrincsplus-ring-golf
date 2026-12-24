# What the physical comparison would already prove

**Result for the reference prices, 24 December.** Even after
optimizing over *all* legal physical data, the right side of
[Paid (8)](Uniform2754WorkerThreePaid.md) depends on Q alone.
It is the same for every installed service and
opponent. The win mass on the left still belongs to the actual
installed experiment. At these prices a proof of (8) would give
a **strictly stronger installed bound** than the one sufficient
to finish the top directly. This is a comparison between proof
obligations. It does not show that either bound holds for the
intended program.

Here is the size of the difference. Put

    H = 2^127,   u = 1/H,   f = 2^−128,   n = Q−2,   1 ≤ n ≤ H,
    β = biasFactor = 1+2^−80,              a = 2^−160,
    C = n·perAction = n(17/2^256+4/2^272),
    α = Refined.massBound,                 A(n) = allowanceAt n.

Write L for the **unnormalized usable** installed win mass of
[Projection §5](Uniform2754WorkerThreeProjection.md). The letters
A and H here denote the price function and the horizon constant.
For the meanings in other notes see the [index](README.md). Let

    D(n) = (n+63/32) u / β − a,
    U(n) = (1+2α) A(n) + C.

For comparison [Projection §7](Uniform2754WorkerThreeProjection.md)
uses `Refined.reducedTier = 1+3α` (`Alias29ExternalRefined.lean`
92–98). That sufficient bound includes the unusable payment and
adds the staged costs separately. Here U(n) is a necessary bound
on usable mass for a particular comparison. Section 2 accounts
for the strong contribution already included in the unit term.

* Under `okRun`, **L ≤ D(n) suffices** for the reference experiment
  bound at this Q. The direct implication uses no price table,
  dispatch, execution or new physical comparison.
* **L ≤ U(n) is necessary** for Paid (8) with the fitted schedule.
  This uses the reserve proof of [Salt (3)](Uniform2754WorkerThreeSalt.md)
  when taking its additional credit. Without the additional credit
  the necessity proof uses just the original family inequality.
  It applies also to the signed global comparison with the
  original `Kept.Execution`.
* The reference constants give, for **every** such n,

      D(n) − U(n) > (1.9687499998 + 0.000066451544 n) u.             (1)

Thus a derivation of the paid comparison, including the price
inputs that would make it useful, already bounds L more than
is required for security. A change of physical marginal or a
different keep cannot avoid proving an estimate of that strength
within this comparison. A proof may of course use a physical
model to *derive* such an estimate.

There is one exact endpoint. With the keygen floor of three
calls, L = 0 for Q = 3 for every reference service, by the
mandatory verification query. Section 5 gives an actual legal
reference network with known Z and S at this and every other
horizon. Sections 6–7 give the quantitative interval and the
remaining issue at larger horizons.

**Sources.** The constants here concern the public reference. Applying
the result to the 2,752 candidate requires separate implementation
hypotheses. Use `63b993cc7d94999003015902f9c563049838c1c2`,
with `F/X` for `Uniform2754FinalX.lean`, `D/X` for
`Uniform2754TransportBottomDriverX.lean`, `O/X` for `D/OuterX`,
`I/X` for `Uniform2754ImagesKeptX.lean`, `A/X` for
`Alias29ColumnX.lean`. Two references are on the series branch.
They are the global consumer in
[`F/Global21`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/054e2cfc392b5acf1cb58f149f7151c1f6db6732/src/Uniform2754FinalGlobal21.lean#L50-L55)
and the `kg` premise in
[`F/CandidateSecure`](https://github.com/bramcohen/shrincsplus-ring-golf/blob/054e2cfc392b5acf1cb58f149f7151c1f6db6732/src/Uniform2754FinalCandidateSecure.lean#L52-L80).
The sufficient comparison and the constants in (1) can be
stated using the definitions on main. The necessary direction
uses the paper statement Paid (8), which has no named Lean
counterpart on this revision of main.

Use ordinary real probabilities. Each mean used
below is finite, and every nonnegative amount can be embedded in
ℝ≥0∞ at the reference interface.

## 1. The direct sufficient comparison

Fix z and its opponent. Let κ be `original (runDomain z opponent)`,
g the map `fixedFailures z opponent`, and m(k) the probability of
`InstallGame.wins Q` in `refreshedTrial` at k using `saltPositions`.
Set

    L = Eκ [1_usable(g(k)) m(k)],
    b = Prκ[¬usable],    w = Prκ[usable ∧ ¬strong],    s = Prκ[strong].

The numerical cutoffs in `MomentKeyMass.lean` 12–22 show
strong implies usable, so s+w+b = 1. The actual prior satisfies
`Laws κ g`. Use the identity lower kernel, `fixedForest` and
`Keys.laws`, exactly the specialization in `F/Fixed21` 71–81,
103–110 and `F/Run21` 96–97. Hence

    b ≤ a,       w+b ≤ α                                             (2)

by `MomentKeyMass.usableMass` 73–74 and
`Alias29ExternalRefined.strongRatio` 68–70.

Take `okRun : ∀ sk, LocalMatches z sk`. Apply
`F/Eager21.experimentBound` 97–101 to `candidateRun z` with
the actual domain and seed. Both domain inclusions follow from
the union in `F/Run21` 50–54. The installed factor on the right
is exactly Eκ m by `F/Fixed21.refreshedMean` 60–69. Therefore

    Pr[experiment win within Q] ≤ 2^−132 + β Eκ m
                                ≤ 2^−132 + β (L+a).                (3)

The last step uses only m ≤ 1 and (2). Inserting D(n) yields
(n+2)u = Qu, since 2^−132 = u/32. The coefficient 63/32
comes from spending the unused two positions once after that
fixed term. No truncation or paid replay is involved. If the
unusable contribution is computed exactly, replace a by that
contribution and the direct sufficient threshold increases.

## 2. A necessary bound for every physical comparison

At a usable k, take arbitrary admissible data with the exact
product law of Paid. Let zₖ be the maximum signed net there,
integrated over its exterior, fibre, starts and digest coordinates.
Write z₋ₖ for its deterministic lower estimate from Paid (6).
Let Sₖ = f E[J | k] as in Salt §5. Either use that reserve
throughout this section or put Sₖ = 0 throughout. The key
inequality is

    z₋ₖ + Sₖ ≤ zₖ + Sₖ ≤ line(k,L₀,row)                            (4)

for every permitted lifetime L₀ and row. To see the second
inequality use the maximizing `Retained` of Paid §2 in
`O/MeterFamilyCost.pays`, strengthened by Salt (3) if using Sₖ.
Subtract `actual` with its sign. Use the main and rare game
identities of `F/Kept21.physicalNet` 61–77 with the same driver.
The line is an average of quotes. It is nonnegative.

Now assume the fit, nonnegative room plus gain and range premises
of `F/Schedule.strongSchedule` 23–35 and `weakSchedule` 54–59.
At the common strong row the right side of (4) is at most A(n).
At the common weak row, with lifetime 2⁴⁰ and retry exponent
zero, it is at most 3A(n). This substitution is valid for
every driver, including one chosen separately at each key.
The bound holds pointwise on the inner law before taking its
expectation. In particular no minimization after observing any
of the coins is needed.

Integrating over usable k gives

    ∫ (zₖ+Sₖ) dκ_usable ≤ (s+3w) A(n) = (1−b+2w) A(n)
                                       ≤ (1+2α) A(n).              (5)

There are two *additional* copies of A on the usable weak
keys. Nonnegativity of A follows from `RootFundRetry.lean`
46–50. The constant C of Paid (8) is **outside** this integral.
Thus (8), even with exact Z, implies L ≤ U(n). Paid (10)
implies the same via (8).

For the old global consumer, `Fresh.Kept.supply` produces a
`Retained` on the same data. The signed net at any such record
is at most zₖ by Paid §2. Taking the positive part preserves this
upper bound since zₖ ≥ 0. The installed terms on unusable keys
are identical on the two sides and cancel before (5). This proves
the old comparison implies L ≤ U(n) too, with no Salt premise.
The two tests of §1 and §2 use exactly the same L.

## 3. What changing the physical data can do

In fact even the optimized right side of Paid (8) can be
specified without an installed program. Here and below restrict
this assertion to the freely chosen basis, dispatch and record
fields of that comparison. Additional application constraints,
such as pinning the program in the dispatch to a particular z,
could decrease the maximum.

Fix a usable failure pattern g₀. Take one `Physical.Basis` p and
one `Dispatch Q` x. For each triple i of fibre b₀, starts r and
digest table h, fix the table-independent secret and a function
from tables to hashes. These are allowed *joint* choices over
the triple, as in `O/PhysicalRetained` 34–48. Let

    Z(g₀,p,x,i) = E_{T,d} [V(copy(T,d))·[ℓ∨premium] + [ℓ∧premium]],
    P(g₀,p,x,i) = Z(g₀,p,x,i) + f E_{T,d} J.

Suppress the chosen record inputs in this notation. Use the
plugged dispatch at b₀ and the game of p at g₀. For the
deterministic lower version replace Z by `E_W[Vq+h₋]` of
Paid (6). The same proof works with J omitted. In each version
define

    M(g₀) = max E_i P(g₀,p,x,i),                                   (6)

over p, x and the indicated record inputs, taking the i law
associated to this p and g₀. The maximization is **outside**
the expectation over i for p and x. In particular x cannot be
selected from the future digest answers. Nor can the winning
secret be selected using W. There is no assertion of a feasible
algorithm for finding this maximum.

Here is why it is a maximum.

1. For fixed g₀ the law of i depends on p only through its
   `Carry`. In `O/Tier` 29–43 the value used by the game and
   decoder is the carry together with `pure false` and its bound.
   The auxiliary configuration and source do not enter those
   two laws. `O/Wired` 45–53, `O/Fib` 39–46, 53–56,
   `O/PhysicalBook` 46,57 and `O/PhysicalKept` 47–60 identify
   the original draws. Equivalently use `O/PhysicalSample.exact_billed`
   45–50 on the nonnegative payoff, with the independent fair
   tape inside the integrand. This last application comes
   **after** forming the nonnegative net of Paid (1), so no
   assertion of nonnegative signed side is required.
2. There are finitely many carries by `Alias29ExactDraw.lean`
   11, `Alias29Layout.lean` 7–9,51, `Alias29Masks.lean` 8–11
   and `Alias29Map.lean` 14–17. The carry is a function on
   finite sets with finite values. At each i, T and d the only
   quantities used in P are three bits and a count in 0,…,n.
   All these index sets are finite, independent of the program
   type and sizes. Hence there are only finitely many possible
   arrays and weights. For the lower version, include the stop
   bit and whether the scanned prefix has a mark on the inverse
   tape. Equation (4) of Paid is the mean of this last bit.
   This proves finiteness of the image, without treating the set
   of programs as finite.
3. Section 5 supplies an inhabitant. Each fixed selection in
   (6) supplies an admissible record by Paid §2, including at
   triples of zero weight. Unusable patterns can use the same
   dummy fields with keep false and fee zero.

At fixed original key k, each exterior value gives one of these
choices at g(k). Its mean cannot exceed M(g(k)). Conversely take
one maximizing choice for each usable failure pattern. Use a
singleton exterior at every k, with that choice at g(k).
The allowed fields are functions of k, so all these choices
can be made simultaneously. Thus, writing τ for the law of
g under κ, the exact existence test for this version of Paid
is

    L ≤ C + Σ_{g₀ usable} τ(g₀) M(g₀).                             (7)

This uses no equality between a conditional law of installed
paths and a physical table law. It would be a mistake to infer
such an equality from (7). The comparison itself asks only
for a scalar inequality. Section 4 checks the last possible
dependence of its optimized right side on the installed system.

## 4. The law τ does not see the extra queries

Let B be `Bank.book`, the set of all one-block queries
(`Uniform2754ImagesDomain.lean` 10–15). Let D be any finite
domain containing B, including `runDomain` of any service and
opponent. For any table x on D, put y = x restricted to B
and keep the same secret. Claim that `fails exactCut` computed
on (sk,x) for D equals the value for (sk,y) on B. In both
cases use `F/Fixed21.openOfCover`. The fully extended hashes
agree at every q in B by `A/Contest.extend`. This suffices as
follows.

* In the leaf source, `A/FamilyComplete` 15–22 computes tips
  by `Fts.raw`. Use `A/FamilyValue.value` 19–30 with the same
  accepted point. Its `SameAt` premise is equality at
  `ringQ` queries (`A/FamilyFts` 12), all one-block by
  `Alias29RingPacket.lean` 25 and `Alias29Query.lean` 65–66.
* The remaining tips and all check inputs use `Ht.nd` in
  `A/FamilyProduce` 17–40. To compare it across domains use
  the induction of `A/FamilyHt` 53–97. In the coefficient
  computation compare the words at `wirePrfHt`. At a chain
  or fold step, compare `wireCircuit 1` and invoke the induction
  hypothesis at the common result. The terminal circuit and
  optional repeat need `wireCircuit 1` and `wireLeaf2`.
  All are one-block by `Alias29TreePrf.lean` 22–30,
  `Alias29TreeHash.lean` 29–32 and `Alias29TreeDouble.lean`
  97–99,109. This repeats the proof using equality at those
  specific queries. Equality at *all* multi-block queries
  satisfying the weaker `available` predicate is not assumed.
* By `A/FamilyInvariant.make` 43–47 the same secret gives the
  same seed to each source. The tests now agree, as do the
  tips that determine the address in `A/FamilySource.draw`
  26–38. The chosen queries are in the layer region, hence in B
  by `openOfCover` applied to B itself. Their values agree.
  Therefore `read`, `misses` and `bad` agree at each position
  by `A/Forest` 29–34 and `A/FamilySource.build` 52–59. The
  remaining filter is the same `exactCut` on equal inputs
  (`A/FamilyExactCut` 21–24). Now apply `A/FamilyCut` 19,34–37
  to all four sets.

Finally, `A/Reseed.original` 15–19 draws a uniform secret and
an independent uniform table. Each B-table has exactly
`|Ans|^(|D|−|B|)` extensions to D. Thus restriction gives exactly
the B law and the claim proves equality of τ. This is only
about failure labels. The actual program can use other queries,
so no restriction of its *winning* experiment to B follows.

## 5. An exact endpoint and a legal physical reference example

**Installed side.** Suppose `kg : ∀ h sk, 3 ≤ calls h
(candidateRun z .keygen sk)` as in the cited `F/CandidateSecure`. Every successful
installed trace consumes at least four counted queries. Indeed
`F/Fixed21` 57–58 and `F/Canonical21` 69–72 put the resampling
and packet draw outside `F/RawTrial21.liveTrial` 55–57. Its
excluded case is a loss. Otherwise fix the resulting hash,
the secret and any player coins. `F/Game21.after` 16–23 needs
a key, a final candidate and a successful `checkForgery`.
The key costs at least three. By `A/Contest` 62–65, acceptance
requires that the verifier return some value. In `I/Program`
48–55 the unsuccessful unpack returns none. The other branch
reads one hash before invoking the checker. The counter of
`A/Contest` 329–341,382–383 adds these costs even on a repeated
address. All other costs are nonnegative. Thus L = 0 for Q = 3,
without conditioning the player on any physical transcript.
More generally, if a particular service has proved lower bounds
k₀ and v₀ on the calls of returning a key and **accepting**
a verification, the same proof excludes Q < k₀+v₀.

**Physical side.** The following legal example uses the reference
rules without changing any parameter. It witnesses existence of
the data of §3. It also distinguishes a nonzero reserve from a
retained positive win. Take one exterior and any usable g₀.

* Use width `w16`, zero key, zero fuel, empty lists and, for
  every policy request, t = 0 and s the range of `NS 0`.
  The three side conditions in `Uniform2754CallsGate.lean`
  16–21 follow from `Alt131` 30–32 (CT 0 > 0 and NS 0 ≤ NX 0)
  and the cardinality of a range. Take the all-zero place
  for the one configuration in the basis. Use the reference size,
  constant `pure none` programs, zero coins and zero public key.
  The setup returns this key with the constant service granting
  nothing, returning no signature and answering zero. Set the
  carry to the constant zero and the source channel to grant
  false, payload none, fibre and other answers zero. These
  supply `D/Conserve.Config` 23–35, `D/Service` 18–21,
  `D/Trace` 20–24 and `O/Tier.Basis` 29–34.
* In the network use the same common data, these specs at every
  place, the constant channel, route none, signing and issuing
  replies none, digest and other read replies zero. For the
  player field choose a fixed list of n identical public reads
  of the one-block word string (2,0,0,0,0,0,0,0), ignoring the
  answers and returning none. In the basis one may use the same
  player. No randomness or signing requests are needed. See
  `O/ServiceSpec` 33–52, `O/ServicePanel` 33–39,55,
  `O/MeterFlow` 35–37 and `O/MeterNetwork` 34–52.
* Use `Dispatch.fixed`, `O/MeterRecord` 35–38. Both dispatch
  equations are reflexive. Plug in the fibre as the reference
  requires (`O/PhysicalDispatch` 45–62). Keep false, fee zero,
  secret and retained oracle identically zero give an admissible
  `Retained`. The validity and comparison antecedents are empty.
  The kept `Execution` fields are likewise vacuous with this
  keep. Its prescribed surcharge need not be zero.

For every physical table the keygen program returns none, so
V = 0. In the *simulated* session `D/Raw.compile` 39–47 starts
the player at the fixed public key. It performs all n asks by
`D/Lifetime.restrict` 16–22 and `D/UnderCap` 16. The repeated
reads remain commands even though they are cache hits. This
address is outside and unframed by Salt §1, so it has no target
by `O/MeterPhysical.off_target` 35–45. There is no output mark.
The digest path has neither a digest nor a sign, hence no entry
in `advSeen` and no `signal` by `A/Signal` 16–18. Therefore the
premium vanishes, and so does the overlap regardless of the
local loss. Paid (1) gives **Z = 0**. All n positions are
salt-shaped asks, giving **S = nf** with the additional reserve.
The scan completes. At Q = 3 the installed mass L vanishes by
the call argument. On each usable physical component of this
example Z = 0 and S = f. This endpoint
does not supply a positive installed comparison at larger Q.

## 6. The quantitative interval

**A guaranteed minimum on every quote.** Set

    c = Alt131.c = (2^59+131)/(131·2^179),
    B(n) = n f + 1−(1−(c−f))^n.

At x=c with no prior hit, B(n) is R(n,false) in
[Trace (11)](Uniform2754WorkerThreeTrace.md) and B(n,0) in
[Salt (2)](Uniform2754WorkerThreeSalt.md). These are the two
branches of `D/LiveReserve` 38–46, specialized to the branch
without a hit.

By `Alias29External.lean` 43–50 each price x lies between c
and one. The stopped cost is nondecreasing there, by monotonicity
of the nth power on the nonnegative bases 1−(x−f). The
additional `leave` is nonnegative by `RootMainBad.lean` 19.
Thus `A/Stopped.charge` 26–29 is at least B(n) on every
sample. Average under the normalized sample law in
`F/Schedule.quote` 26–28 and then in `O/MeterQuote.perTape`
33–39 and `O/MeterLines.line` 35. Every line in (4) is at
least B(n). The rare exponent zero adds nothing.

Consequently, in a **line comparison** one can use
`max(B(n), zₖ+Sₖ)` at each usable key. It satisfies both
quote bounds. A sufficient condition for that argument, even
without estimating zₖ, is

    L ≤ (1−a) B(n) + C.                                           (8)

Indeed the usable mass is at least 1−a. Use B(n) on usable
keys, the actual installed probability otherwise and C outside
the expectation in `F/Outer.mixed_horizon` 49–57. Alternatively
the implication follows from (1) and B(n) ≤ nc < A(n). This
is a lower bound for the **line**, not for the net Z. The
legal example in §5 has zero Z. Never insert B(n) as if it
were a retained award or add it to the full price.

### Reproduce the constants

The [calculation](scripts/Uniform2754WorkerThreeThreshold.py) uses the
following exact formulas. They also give an independent way to
check the normalization. With t = `Windows.tier`, p =
`Primary.allowance` and h = `half131`, write

    t = 1+5/2^24,   p = 1+2^−106,
    loaded(n,v) = p { β [t v + 3a + n h + 2^−366 + (33/10)·2^−130] + f },
    λ = (u−p β h)/(p β t u),     δ = loaded(0,0)/(p β t u).

Here `Short2755.lean` 16–17,64–70 supplies Z₁, Z₃, Z and
npos. `Windows93.lean` 8–14 and `Outer.lean` 29,37 give
the header term h, t, f and p. Use `Rates.lean` 10,
`Close.lean` 23–24 and `RootFundCore.lean` 18 for the combined
cost. Two occurrences of a come from the first input in
`loaded` and one more from `combined131`. `RootFundLimit.lean`
19–25 and `RootFundRetry.lean` 46 then give

    A(n)/(n u) = 0.99               for 1 ≤ n < 100,
                 λ − δ/n           for 100 ≤ n ≤ H.

The larger branch is increasing and already above 0.99 at 100.
Set `ρ = (1+2α)λ + perAction/u`. Compute α also as the sum of
the four reciprocal bounds in `Alias29ExternalRefined` 68–90.
The script checks its equality with `massBound`. It verifies

    U(n)/(n u) ≤ ρ < 0.999933548456,
    1/β − ρ > 0.000066451544,
    63/(32β) − a/u > 1.9687499998.

The latter two inequalities imply (1) for the full range by
linearity. The normalized B(n) decreases, since the nonconstant
part is proportional to the mean of the first n powers of
1−(c−f). At H the ratio `(1−a) B(H)/(H u)` exceeds
0.879419058130. To evaluate the power, expand 1−(1−x)^n with
x = c−f. Consecutive absolute terms have ratio
`(n−k)x/(k+1)` after degree k and nx < 1/2. Truncate after
degrees 48 and 49 for lower and upper bounds, ending at n
if earlier. The script also brackets the powers independently
by repeated squaring, rounding out to 448 fractional bits at each
multiplication. It checks intersection at 382 horizons, the powers
of two and their immediate neighbors in range plus 99, 100 and
101. No floating-point powers are used.

All entries below are **millionths of n u**. The first column
of prices is (8). Round it and D down, and U up. The last column
rounds the exact rational D−U down independently. At n = 100,
2⁴⁰, 2⁹⁰, 2¹²⁶ and 2¹²⁷ it exceeds the difference of the displayed
endpoints by 0.000001. The script checks this for each row.

| n | Line guarantee | Necessary U | Direct D | D−U |
|---|---:|---:|---:|---:|
| 1 | 977099.236641 | 990000.047644 | 2968749.999883 | 1978749.952239 |
| 99 | 977099.236641 | 990000.047644 | 1019886.363635 | 29886.315991 |
| 100 | 977099.236641 | 990808.550733 | 1019687.499998 | 28878.949266 |
| 2⁴⁰ | 977099.236641 | 999933.548455 | 1000000.000001 | 66.451547 |
| 2⁹⁰ | 977099.236640 | 999933.548456 | 999999.999999 | 66.451544 |
| 2¹²⁶ | 924460.801034 | 999933.548456 | 999999.999999 | 66.451544 |
| 2¹²⁷ | 879419.058130 | 999933.548456 | 999999.999999 | 66.451544 |

## 7. Which route remains live?

### Retire the unconstrained terminal projection as a way to find the proof

Projection §5 optimizes over auxiliary laws for already fixed
data. Its allocation can even randomize. Requiring a deterministic
map does not enlarge the possible mass. Paid §2 optimizes over
the records on fixed data, and (7) optimizes the physical fields
themselves. Even at this last maximum one still has to prove an
installed probability estimate below D. This is the reason to
stop looking for the missing argument in the free choice of a
universal keep or of a projection of terminal outcomes alone.
The same reasoning applies to `fromProjection` and the widened
Salt version via §2.

This conclusion concerns the **work done by those interfaces**.
It does not prove that the comparison is false, or that a
particular transport giving the stronger estimate would be hard
to prove. An explicit replay can explain why an installed event
is covered by prices. If that is the proof, it is the replay
and its accounting that do the work. L itself is a probability
in the renewed, packet-installed and filtered experiment, with
unusable keys omitted. Only the implication (3) to the original
experiment is used.

### What the receipts and price inputs actually say

In `F/Run21` 59–82 the high, four, three and other bounds, the
ledger and the numerical caps and pool lead to the schedule
hypotheses. The estimate so obtained is for a quote at a row
chosen once for the class of games. None of those inputs
mentions an installed outcome. In particular paying the low
grid or the high tail cannot imply a lower bound on a retained
win probability.

The remaining input in that version is `Evidence` **per
supported usable key**, `F/Receipts21` 47–64. The three pins
on supported fibres and digest tables identify the seed, oracle
and keep. `O/PhysicalKeptMeasured` 53–61,67–81 transfers the
visible award to that record. The genuinely quantitative part
is `paid`, a `Slots.Receipts` of `O/PhysicalReceipts` 33–41.
Its `transport` theorem starts at 42.
On its baseline law it asks for

* `game`, the installed amount bounded by the mean of `actual`,
* `remains`, the mean of `clean` bounded by the raw kept award,
* `covers`, a pointwise bound on `actual` by `clean` plus the
  seven slots per time and the ordered fees, with `Prefix` and
  `classified` making these charges payable.

These two mean comparisons use positive-part conversion of
rational means. Use nonnegative scores when interpreting them
as probabilities. The field `covers` is local on the baseline
sample. Neither `game` nor `remains` gives a correspondence at
each of the 84 price cells. Such a correspondence, if used,
has to be **proved** to supply the comparisons. `transport`
then bounds the difference by `Expense.charge`, at most
`8.251 n/2^256` by `O/PhysicalExpense` 29–43. The retry term
uses `O/PhysicalKept.side_fit` 78–90 separately. The resulting
sum fits C. With the prices, this also entails L ≤ U(n).
The receipts are useful as a way to *construct* a cover.
Simply requiring `remains` under a physical product law
reintroduces the projection problem of Projection §6.

### A smaller sufficient statement on the actual sampled classes

I would pursue a sampled comparison **before** making any
universal keep. Here is a version that uses the existing local
and quote inequalities without a global physical record.
It isolates where a genuine extension is needed.

Take a finite mixture of components j with total weight at
most one. A component supplies the following data.

1. Choose a quiet reference game G (`oth = pure false`) in the
   family of `strongSchedule` or `weakSchedule`. Supply the
   corresponding Spec or wide usable data, and the digest law
   required by `O/MeterQuote.reader_bound`. Choose one network
   v, base exterior R and mask k. They are fixed before starts,
   digest table and tape. A fibre may be part of j if the
   remaining draws still have their stated conditional laws. Write mS and mW for the two total component masses.
2. Take a nonempty class S which is **exactly**
   `accepted R (v.observed Q G r h) (v.cells G r h) k`
   for all supported r,h. Given j, use T uniform on S,
   independently of the starts r, digest table h and fair tape
   d. The latter three have their reference product law. In
   particular no restriction on T according to future answers
   or eventual survival is allowed at this step. By
   `O/MeterStamp.seen_same` 37–38 the mask of a fixed v is
   independent of r,h. If using the original dispatch chunks,
   `O/MeterDispatch.exact_mask` 48–53 supplies the equality.
3. Compute ℓ and the single premium P on this draw, using the
   actual network alarm at lifetime 2⁴⁰. Write 𝔼 for the
   unnormalized mixture integral. Supply a score 0 ≤ V ≤ 1 on
   the same draw, possibly with further conditional randomness,
   and nonnegative numbers b₀, b₁ with

       L ≤ 𝔼 V + b₀,
       𝔼 V ≤ 𝔼 (ℓ + P) + b₁,
       b₀ + b₁ ≤ D(n) − (mS+3mW) A(n).                            (9)

   The first two inequalities can be combined. Keeping them
   separate locates the installed marginal and the local replay.
   A concrete sufficient second input is
   `𝔼 [V · [ℓ=0 ∧ P=0]] ≤ b₁`. Only this uncovered part of
   sampled wins needs another payment. The proof may replace
   it by any summable upper bound. In particular a proof by
   first difference needs an argument about one actual history,
   with no quantifier over unrelated continuations.

**Proof.** Fix j,r,h,d. Apply `O/ServicePrice.charge` 69–71
on S with `Network.baseTable`. It bounds the class mean of ℓ
by the class mean of the sum of input prices. Add the class
mean of P unchanged. By `O/ServiceSignal` 38–39 this gives
the mean bill. Average d to obtain `Network.due`. One must
apply `charge` on the full S, even if the cover was argued
only on wins. This step permits correlation of the bill and V.

For each fixed T use `O/MeterStamp.tagged` 43–45 for the
permitted lifetime. The hypotheses `capped` and `payable` of
`O/MeterPayable` 38–47 give safety and the invoice at r,h.
Apply `O/MeterQuote.reader_bound` 40–54 with m equal to due.
This averages starts and digest law at the fixed T and leaves
the fair mean of `perTape`. That is the quote of the prechosen
driver for that T and tape. At the common strong row this
quote is at most A(n). At the weak row it is at most 3A(n)
by the zero-exponent specialization. Average now over T in S
and then over j. Thus

    𝔼 (ℓ+P) ≤ (mS+3mW) A(n).

The argument uses no lower bound on |S| beyond nonemptiness.
No extension of the table law to the rest of the universe is
made. It needs no `Valid` or `Certified` field for a surrogate
winner. Insert (9) in (3). This proves the claimed sufficient
statement.

The original `Laws` were used to bound the omitted installed
mass in (3). For this sampled mixture it suffices to bound its
actual weights. For example, with b₀+b₁ ≤ C and mS+mW ≤ 1,
the uniform condition

    mW ≤ 0.000033252044                                           (10)

suffices. Indeed the exact script checks

    ((1/β − perAction/u)/λ − 1)/2 > 0.000033252044.

This weak-mass threshold before rounding is more than 1381α.
Multiply by n u and use §6 and the positive intercept of D.
If mW ≤ α, then (mS+3mW)A(n) + C ≤ (1+2α)A(n) + C = U(n).
Thus (1) still gives a strict lower bound on the room for extra
losses after spending C. The script checks the constant and
linear coefficients of this lower bound separately. Equations
(9)–(10) only need a bound on the actual weak mass, or the
weighted price in (9). A dropped component must be covered by
b₀ or by another proved bound.

### Scope of the sampled price

With Salt §§4–5 one may add fJ inside the priced mean of (9).
For a single class the proof is the same. Add fJ unchanged
while averaging the loss inequality, then use the strengthened
invoice at each T. The salt charge and the premium remain
distinct. Do not separately count a salt discrepancy already
covered by this term.

For the full W2 proposal this still leaves ordinary inputs,
additional output marks and stages. Use the local law of
Projection §7 before filtering, including any exchange on the
other tables. If the clean score also needs ordinary input
fees or an enlarged union of marks, prove the corresponding
strengthened **invoice on the same continuing path**. The
ordinary inputs need their prefix bounds and the grouped
predecessor reserve. A second independent premium cannot be
inserted in (9). The existing `reader_bound` for the old invoice
does not by itself price these additional events. Exceptions,
retries, late payments and any unmatched mass are taken out of
the **one** budget b₀+b₁, except where already paid by the
invoice. No hypothesis in (9) lets one choose the mask or
the schedule after seeing the installed result.

For an actual program the first useful proof target is the
first inequality of (9) with an explicit sampling law, together
with the bound on *uncovered* wins in the second. This is where
one needs a specified key program, the returned signing words,
the acceptance predicate and the first-disagreement analysis.
`LocalMatches` in `I/Lazy` 106–112 constrains the calls and
optional retry stage of `localRun`. It contains neither `key` nor `check`
of `I/Cache.Service` 34–37. Reference `TOP_OF_CHAIN.md` §7
records the absence of a concrete Service on that revision.
The price bounds alone cannot supply this step. Beyond the
endpoint of §5, no value of L or positive implementation-specific
margin is claimed here.

## 8. Referee checks

Verify the uses of `experimentBound`, `refreshedMean` and
`usableMass` independently of the schedule. Compare all
domains on one-block addresses in §4. In (6) check the order
of the quantifiers for the dispatch and secret and the finite
image of the *values*. In (7) keep the original usable mass.
In (9) check exact equality of the accepted class, independence
of the displayed draws and the order of the two averages before
using a common row. In particular check that the ≤ direction
of `charge` is used only after summing over T on S.

Run `python3 -IB scripts/Uniform2754WorkerThreeThreshold.py` here.
Python 3.11 and 3.14 agree with stdout SHA-256
`e902a23a4534b05f65df6c008a1bf512e036b444854f307e91d88dac516b3183`.
The program verifies source arithmetic, coefficient signs,
outward rounding and the displayed numerical bounds. It does
not simulate a service or test the existence of the marginal,
the sampled cover, `okRun`, or the fit hypotheses.
