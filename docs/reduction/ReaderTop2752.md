# The last expectation in Reader2752

**Conditional paper proof at `f8e7a11a0d`.** This gives the integration
step for [Reader2752.top](../../src/Uniform2752SecurityImages2752.lean)
and states what each physical proof must deliver. It separates three
operations on a finite distribution. First delete failure under the
original table law. Then compare paths on the installed law. Finally
average the reader charge using the source key marginal. In particular
the key on which the price is quoted includes the secret, so one cannot
use that conditioning to count guesses of the secret.

Take the images s = images2752, a player a and 380724 ≤ Q with q = Q−2
at most 2^127. Set N = q−4, f = 2^−128, β = 1+2^−80, C = 119808 and
B = 26 C = 3115008. Use the notation win(a,Q) of
[EndToEnd2752](EndToEnd2752.md). The goal for the **same** amount
used in Comparison is

    win(a,Q) ≤ ENNReal.ofReal (β : ℝ) · expectedValue keys amount,
    keys = avgKeys nu (Experiment.original D).

The proof below also works if the two marginal identities in §2 are
replaced by the indicated one-sided inequalities. It never needs an
equality between the two tables on each draw.

## 1. From the experiment to a retained installed win

Use one finite D throughout. Include [runDomain2752 a](../../src/Uniform2752RunDomain.lean),
the lifted everyMessageSucceeds footprints for every secret, actual
coefficient requests at every seed, and all the additional coordinates
used for the serviced path. For the latter, first fix the finite player
tape bound and the horizon, then include the union over possible public
keys, tapes and finite answer histories. This avoids choosing the domain
from an already sampled table. The domain contains the game footprint by
domain_sub. Put pg = machinePrograms s.

For fixed sk and assignment g on D define H(g) = extend D ∅ g and

    w(g) = InstallGame.withKey pg a Q sk H(g),
    all(g) = [evalWithAnswerFn H(g) (s.everyMessageSucceeds sk) = true],
    v(g) = if all(g) then w(g) else 0.

Here brackets denote a proposition, and w and v are rational. By
chance_ok, 0 ≤ w ≤ 1, so w ≤ 1[¬all] + v pointwise. Under uniform g
the first term has mean at most f by Completeness,
[everyMessage_probability_eager](../../src/HonestOracleEager.lean)
and every_true_iff. This is a single test of all messages against a
single table. No union bound over individual messages is necessary.

Take the actual coefficient seed σ(sk) and its cover in D. For fixed
raw table ρ define the continuation by drawing a uniform z on D,
setting g′ = install σ D cover ρ z and returning (false,0) on ¬all(g′).
Otherwise run `runFixed H(g′) (after pg a sk) 0`. The event is
`InstallGame.wins Q`. At fixed z its chance is v(g′) by cases, so
averaging z gives exactly rawMean σ D cover v ρ. This ports
[trialStep_mean](../../src/Uniform2752MachineTransferGame.lean)
with the Boolean deletion test above. The old Plan.lost test is absent.

Apply [idealEqTrial and transferAtKey](../../src/Uniform2752MachineTransfer.lean)
to v and this continuation. Write X for the indicator that all(g′) and
the counted win both hold under the installed draw. At each secret,

    mean_g w ≤ f + β · E[X given sk].

Average over the uniform secret. By machine_experiment and
[InstallGame.eager](../../src/Uniform2754FinalGame21.lean) this yields

    win(a,Q) ≤ f + β E_inst X.                                     (1)

Equivalently one can couple to an actual fixed player tape using
[withCoins](../../src/Alias29ColumnCoins.lean) for the counted computation
with a common bound over sk. Neither the player coins nor the resulting
table are conditioned on all. In particular there is no requirement to
prove a small failure probability on the installed law.

## 2. Exactly which two marginal checks suffice

Use a finite weighted space Ω with probability weights pω for the
joint service of [MachineReader §§2–4](Uniform2754WorkerThreeMachineReader.md).
Take X′ on Ω to be the retained counted win on the destination, K its
source key, U the usable event at K, ε = Pr[¬U] and u = 1−ε. Write T
for the sum of suffix fees and η for the indicator of the signal or any
suffix mark. Set both to zero off U. Let E without a subscript mean
the sum with weights pω. Only the following comparisons are needed.

* **Destination.** E_inst X ≤ E X′. Equality follows if the destination
  secret, installed assignment on all of D and player tape have the
  installed trial law of §1. For the inactive keys one can instead
  establish E_inst X ≤ ε + E[1[U] X′] directly by restricting a
  measure-preserving coupling to its usable part and charging the
  omitted mass at one. The restricted measure has total mass u.
  Equality of single-coordinate marginals cannot establish this test.
* **Source.** For λ = keys we need

      ε + 4 f u + E(T+η) ≤ E_λ amount.                             (2)

  In addition require ε ≤ 2^−160. This follows from usableMass and
  [law_of_facts](../../src/Uniform2752MaskFirstFacts.lean) when K has law
  λ. For a direct sufficient test on each usable key k take

      ∑_{ω:K=k} pω (4 f + Tω + ηω) ≤ λ(k) amount(k).

  For unusable k use Pr[K=k] ≤ λ(k) amount(k). Sum these inequalities.
  This form needs no division at a zero-mass key and still works if
  amount overpays. With exact key marginal and amount one on unusable
  keys the second test is equality.

To see the source test for the quoted reader, fix a supported usable key
and tag b of its auxiliary coin. Compare the **joint** law of the fair
q-word tape, starts and options against the law defining tables for the
projected player at lifetime 2^40. The terminal replay identifies the
readout on each supported draw as 4 f + T + η. The first four positions
are asks at the one-block word 255, even when the action is cached.
They charge f each and cannot mark. Any original player asks at that
address still belong to the suffix. The fee is added even when a mark
coincides with a signal. The event component counts that outcome once.
Average first at that tag, then over b with its conditional weights.
Multiplying by λ(k) gives the displayed test for the readout mean.
[posted_pay_ext](../../src/Uniform2752FinalPExtMeterBound.lean) bounds
this same mean from above for cmp. Substitution of an unrelated mean
bounded by the same quote would not imply (2).

The marginal λ is explicit. [nu and avgKeys](../../src/Uniform2752MaskAverage.lean)
and [original](../../src/Alias29ColumnReseed.lean) give the mass
ν(ρ)/(|SecretKey| · (2^256)^|D|) to (ρ,sk,y). To establish this on Ω,
keep the unused source words as well as the installed records. For
each supported ρ and sk one needs the full uniform assignment law
after averaging the prepared records. A permutation of the free words
suffices on a fibre where the coordinate set is fixed and the free
words have product measure. If that set varies, first partition by
the preparation that fixes it, and check the conditional product law
there. The analogous destination check must retain the honest test
coordinates. [RowsPremise](../../src/Uniform2752SecurityImages2752.lean)
alone supplies neither the destination comparison nor the terminal
replay.

## 3. Pathwise inclusion before any averaging

Write S for the seed list match, D₀ for nonseed deep and quarter hits,
M for middle hits, A for upper inputs, I for the first inactive issue
and L for exceptional linked events. These variables are nonnegative
and vanish off U. A sufficient physical statement on U is

    X′ = 1 → S ∨ D₀ > 0 ∨ M > 0 ∨ A > 0 ∨ I ∨ η = 1 ∨ L.

Here D₀,M,A are counts, so each positive count is at least one.
Use the following ordered proof on the common draw.

1. Keep a positive retained win. If the seed list matches, pay S and
   stop. A seed on a common prefix remains on the list through the
   first differing response, since the snapshot precedes its answer.
   The list may overcount later hits. The inclusion never needs to
   identify an actual player command beyond a disagreement.
2. Otherwise remove any input hit, paying its class. When none fires,
   Coupled excludes a differing ask. At a differing sign use SignSplitKG
   and the physical identification of first inactive or unavailable
   events. Each needs a witness among the listed charges. Agreement
   with the serviced path on earlier commands is enough.
3. In the remaining case use agree_all and DescentK. Supply the actual
   digest list only on that residual. Use [] elsewhere for the auxiliary
   list by event_nil. Identify the remaining verification failures with
   the charges above, or identify a scan event with the signal.

These are the cases of [pay_cases_keep_g](../../src/Uniform2752PlayerPathKeepG.lean)
before its final summation. This procedure bounds one indicator.
For example, if a failure indicator and an output indicator are both
one and the same mark covers both, their union costs one but their
sum costs two. One cannot first take the sum in that theorem and then
upper-bound it by the cost of a cover of the union.

Thus the destination comparison, in either form in §2, gives

    E_inst X ≤ ε + E(1[S] + D₀ + M + A + I + η + L).                (3)

Indicators I,L are written as numbers on the right. No conditioning
on a win, no previous hit or even agreement of previous answers is
used in pricing these variables.

## 4. The conditioning needed for the prices

A useful sufficient test for a price inequality E Y ≤ E Z on a finite
space is to exhibit any partition and check ∑ pω Yω ≤ ∑ pω Zω
within each part. This follows by summing. Different inequalities may
use different partitions of Ω. Refining the partition after proving a
bound does not in general preserve the bound on the new parts.

* **Seed.** Fix the independent exterior of
  [PlayerPath §4.1](Uniform2754WorkerThreePlayerPath.md), including
  the tape, after marginalizing unused words. This must fix U and the
  serviced candidate lists, leaving both secret halves jointly uniform.
  In particular do not fix K. With 2^128 choices for either half, each
  first seed opportunity leaves at most 2^128 matching pairs. By
  [pair_count](../../src/Uniform2752PlayerPathCount.lean), the union
  has probability ≤ f J on this part for J opportunities. Taking J = 0
  off U gives E 1[S] ≤ f E J. A guard depending on the halves may
  restrict the win on the left, but cannot restrict the counting
  denominator. [fee_sum](../../src/Uniform2752PlayerPathPolicy.lean)
  accounts for these fees in T.
* **Other inputs.** Supply E D₀ ≤ E H₀, E A ≤ E H and E M ≤ γ E Z,
  where H₀ excludes seed fees, H is the upper input fee, Z counts live
  middle tests and γ ≥ 0 is the middle ceiling. Use the live-test
  partitions leaving the corresponding input hidden, with the opened
  upper evaluations fixed at a start. These are the physical tests of
  [MachineReader §5.2](Uniform2754WorkerThreeMachineReader.md#52-integrate-without-conditioning-on-a-win).
* **Transfer.** Let D⋆ count suffix asks at 255, including the inserted
  asks before signs. Supply the [projected-prefix estimate](Uniform2754WorkerThreeLaunchPrice.md)
  E I ≤ f E D⋆ + C f E M + δ with δ = 2^−1500 + B·2^40 f ε.
  This is an aggregate estimate. It need not hold given a source key.
  Supply E L ≤ 6 N f² on the same law.
* **Budget.** Check f J + H₀ + H + γ′ Z + f D⋆ ≤ T with
  γ′ = (1+2^−60)γ. The first four positions are excluded from every
  term here. The seed forms exclude 255, and each suffix choice must
  fund its assigned class once. The [middle rate](../../src/Uniform2752FinalPExtMeterRates.lean)
  already includes the uplift. No extra price is added for the mark
  in η.

As C f ≤ 2^−60, E M + C f E M ≤ γ′ E Z. Adding these tests to (3)
now gives

    E_inst X ≤ ε + E(T+η) + δ + 6 N f².                            (4)

## 5. Closing top with nonnegative arithmetic

Put V = ε + E(T+η). We have V ≥ 0 and V + 4fu ≤ E_λ amount.
Use the following scalar implication over the nonnegative rationals
before casting, with x = E_inst X and t = E_λ amount when finite.

    x ≤ V + δ + 6 N f²,     V + 4 f u ≤ t
    imply     f + β x ≤ β t.

Indeed 6 N f ≤ 3 and

    4 ε + δ/f ≤ (4 + B·2^40)·2^−160 + 2^−1372
               < 2^−97 < 1/(2^80+1) = 1−1/β.

Thus 1/β + δ/f + 6 N f ≤ 4u. Multiply by β f and add β V.
By (4), (2) and (1) this is exactly top. For an ENNReal implementation
one only needs to cast the inequality f + β x ≤ β (V+4fu), then use
(2) by monotonicity. This avoids subtraction, division by a key mass
and finiteness obligations on arbitrary supplied amount values.

The [exact check](scripts/ReaderTop2752.py) verifies the endpoint
inequalities. The only numerical monotonicities used are that the
left debit increases in N and ε and the credit decreases in ε.
The physical work still required is the two marginal checks in §2,
the path witnesses of §3, and the price and budget tests of §4.
The other Reader2752 fields, especially the timed comparison for all
prices, remain separate obligations.
