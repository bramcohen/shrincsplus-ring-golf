# One physical preparation for both reader fields at 2,752

## Statement

At `70b4f85394` fix a player a, 380724 ≤ Q and q = Q−2 ≤ 2^127.
Take the enlarged domain D and normalized Ut, Us, Ub, Uo of
[ReaderAssembly §2](ReaderAssembly2752.md#2-rows-on-arbitrary-arguments).
Use the local row, record, service and path results specified below,
and images2752.Completeness for the honest test. This paper argument
constructs the outer fields of [Reader2752](../../src/Uniform2752SecurityImages2752.lean)
at one preparation. Write

    P = point2752
    K = RawTable × Experiment.Seed D
    λ = avgKeys nu (Experiment.original D)
    F = productFail (L2752 D) (W2752 Ut Us Ub Uo).

For the same Msg, C, coin, v, adv and amount defined in §§2–3 we get

    cmp : Comparison P F coin v adv (fun _ _ => 0) Q amount (fun _ => 0)
    top : win a Q ≤ ENNReal.ofReal (biasFactor : ℝ) * expectedValue λ amount.

The construction gives these fields together with RowsPremise for
the same four rows. The two inequalities quantify over different
objects. The first holds at every key and every applicable quote.
The second uses the unconditional average over all keys.

## 1. Freeze the physical choices once

Use a common bound on the private coins of the actual counted
programs and their compiled services. Take a maximum over the
finite secret and public inputs and finite branches in the
[coin bound](../../src/Alias29ColumnCoins.lean) and the player
compilation. The type Coins itself need not be finite. Represent
[TS](../../src/Alias29ColumnRandom.lean) at bound b by the finite
array of entries in tapeList b, entry (i,n) in Fin (n+1), extended
by zero elsewhere. Drawing these entries independently uniformly
is exactly sampleFnD on that list since it has no repetitions.
Use the resulting **same** tape to compile the player and to test
the counted destination. Take the union of required query classes
and footprints, including the honest test, over all these choices
before sampling. This gives D with runDomain2752 a ⊆ D.

Use [ReaderFirstPass](ReaderFirstPass2752.md) and the local rows of
ReaderAssembly for ft, fs, fb, fo on **every** argument. With these
facts [law_of_facts](../../src/Uniform2752MaskFirstFacts.lean) and
[usableMass](../../src/MomentKeyMass.lean) give
ε = Pr_λ[¬usable F] ≤ 2^−160. Write u = 1−ε.

Let Z consist of positive leaves of the finite choices through
[ReaderMixture §2](ReaderMixture2752.md#2-two-coordinate-systems-for-one-initial-table)
with the high 164 salt bits of its §3. Use leaf mass p(z), retaining
branch indices even when two choices have the same projection.
Each z determines the following data.

* The secret, raw coefficients ρ, private tape, normalized ordinary
  source y and key Kz = (ρ,(sk,y)). Keep unused originals including
  placeholders for overwritten coordinates.
* The record and its prescribed labels, replies, complements, lifts
  and physical placements. Use distinguished source coordinates
  for chain replies and the normalized owner coordinates on y.
  Place them at the actual packets and rebased owner sites on the
  physical side. Retain the pre-exchange physical table with slots
  for physical message and salt replies to be filled later.
* The common record projection used by the public rule, the public
  key and the carry where needed. Keep independent background for
  candidate forms. A full leaf stores more than a service may read.

These are finite probability trees with rational weights. In
particular [nu](../../src/Uniform2752MaskAverage.lean) uses
[installedDraw](../../src/Uniform2752MachineTransfer.lean), a
uniform layout then a uniform member of a nonempty finite fibre.
The remaining choices are finite products, pushforwards or
restrictions to positive atoms divided by their masses. Zero atoms
need no conditional sampler. Use the rational masses for Law, and
their nonnegative casts for ProbComp expectations.

For a fixed ρ and secret, the source probability of a particular
block of m words is 2^(−256m) by ReaderMixture §2. In particular
a prescribed upper cylinder contributes its fixed-word mass times
the uniform completion mass. An owner branch contributes its true
branch mass times the conditional record and completion masses.
Using a separately normalized distribution over successful records
would lose that branch mass. The placement permutations preserve
these counts. Multiplication along the ordered blocks gives

    Σ_(z : Kz=k) p(z) = ν(ρ) / (|SecretKey| · 2^(256|D|)) = λ(k).       (1)

Here λ(k) is the rational atom represented by
[original](../../src/Alias29ColumnReseed.lean) with the independent
raw draw. Project this very tree to (Kz, exposed record) for the
joint of RowsPremise. Equation (1) proves joint_fst. Use the vector
of four W decisions as record on arbitrary k, with evaluation as
the four projections. On support those decisions are keep of the
exposed record by [ReaderAssembly §3](ReaderAssembly2752.md#3-the-joint-law-for-rows-and-comparison)
and [ReaderMixture §3](ReaderMixture2752.md#3-two-orders-of-conditioning).
This gives rec_keep without revealing the whole completion.

## 2. A single table of coin weights

Call z live if usable (F Kz). At such a leaf form the quiet
[scan input](../../src/Uniform2754FinalPEvent.lean) with the
physical carry and oth = pure false. Form dec by decoderP at this
input and mask. Use the strong posted game if strong and the wide
game otherwise. These choices depend on z before the next draw.

For i in [FibTab](../../src/Alias29ColumnDraws.lean) let s_z(i) be
the weight of the **entire** selector drawn by SF dec. Take B to
be the finite set of pairs (z,i) for live z with s_z(i)>0. The
selector type works for every decoder. Each tag b in B identifies
its leaf, hence its key κ(b), and has weight w(b) = p(z)s_z(i).
In particular the key projection need not be stored twice. Define

    Msg = ShrincsGolf.Message
    C   = Option B × Tape q.

Write live k for λ(k)>0 and usable (F k). At live k put

    ξ_k(some b) = [κ(b)=k] w(b)/λ(k),       ξ_k(none) = 0.

Else use the point mass at none. These are rational probability
laws by (1) and the normalization of SF. Take coin k =
[paired](../../src/Uniform2754TransportBottomDriverScenario.lean)
ξ_k q, so the second component has the uniform
[fair q](../../src/Uniform2754TransportBottomDriverFair.lean) law.
For **every** k,b, including zero-mass keys, we have

    λ(k) ξ_k(some b) = [κ(b)=k] w(b).                                (2)

Indeed κ(b) is live by positivity of its leaf. This rectangular
identity lets the proof for top sum over k first.

On matching tags take v from z. Use [ReaderService §§1–4](ReaderService2752.md)
at (z,i) for the raw tree pᵦ, policy Eᵦ and total family Vᵦ. Use
the full rule of [ReaderMixture §4](ReaderMixture2752.md#4-the-free-set-used-by-the-full-service)
in both this channel and its suffix specialization. In addition to
the deep rule it has quarter, middle, recorded and upper families.
On a hidden upper chain input return no prescribed answer,
regardless of the guessed operand. The hit predicate observes
the guess separately. The fixed selector is used on the
supplied option at a framed read. No realized starts, options or
suffix history are in the tag.

The match test κ(b)=k is used only to define the fields on their
full domain. On the physical support it is always true. Remove it
by (2) before varying any free completion. Thus two different leaf
indices with the same service data use the same channel rule.
In particular the rule cannot branch on the old word of a free
address, the placement test for a guessed seed or the conditional
weight ξ_k. The mark and input tests observe the specified events
without changing this rule.

At tape d set adv to the projected player of Vᵦ d with Eᵦ and pᵦ
as in [ReaderComparison §1](ReaderComparison2752.md#1-data-before-selecting-a-price).
Safety is for every permitted lifetime. Timing holds on arbitrary
histories, since the only tape lookup at history length h is the
fallback at h. The policy uses the same guarded mark and rate on
every occurrence of a snapshot. No quote selects the service. At
all other arguments use the stopped player and a fixed quiet input.
A carry for it exists since u > 0 and every live leaf has one.

## 3. Define amount before the quote

Put M = 2^40. Write gᵦ for the chosen game, Aᵦ(d) for the projected
player and Rᵦ(d) for rewardExt from the same policy, tree, tape and
channel. Use [tables](../../src/Uniform2754TransportBottomDriverVisible.lean)
to define

    Uᵦ(d) = tables gᵦ (decodeLaw dec) (Aᵦ(d)) q M (Rᵦ(d))
    aᵦ    = avg (fair q) Uᵦ.

Set amount k to the sum of ξ_k(some b) times aᵦ over B on usable
keys and to one on unusable keys. This gives zero at a usable key
outside support. The sum is in ℝ≥0∞ with nonnegative weights cast
from rationals. No player reward bound of one is assumed.

For a matching live tag [ReaderComparison §2](ReaderComparison2752.md#2-a-local-inequality)
gives for every permitted L and row r

    aᵦ ≤ ofReal ((fair q).ev (fun d => quote q gᵦ (Aᵦ(d)) L r)).

Indeed [permitted](../../src/Alias29ColumnStopped.lean) means M or
q with q ≤ M. Running q steps gives the same terminal core at the
two lifetimes in the second case. The policy, timing and safety
are those fixed above. Use [normal_decoderP or rare_decoderP](../../src/Uniform2752FinalPOuterDecoderP.lean)
with the actual strong test, so the decoder used to form SF is
also the one in this bound.

Multiply by ξ_k and sum. The quotes are nonnegative by the charge
bounds in ReaderComparison §2, so the cast commutes with the finite
weighted sum. Zero weights at unmatched tags can be discarded.
By paired_ev the result is the coin expectation of the quote.
For strong keys [strong_usable](../../src/Uniform2754StatusComparison.lean)
applies and this is mainCost at arbitrary permitted L and r. For
usable nonstrong keys take L=M. The correction in rareCost vanishes
since 1−tries^0=0. Zero-mass usable keys satisfy either inequality
by nonnegativity. On unusable keys other holds by equality.
These are exactly the three fields of
[Comparison](../../src/Uniform2752FinalPAveraged.lean) with n and gap zero.

## 4. Recover the joint draw

For each b write r,H for the tabulated starts and options of
tables and d for the fair tape. Let πᵦ be the conditional product
of their three laws. The starts use (config gᵦ).r0Dist, the options
use ST dec, and d is independent of both. In particular H is
sampled independently of the selector given z. The joint law on
live leaves gives (b,r,H,d) mass w(b)πᵦ(r,H,d). On unusable z use
mass p(z) followed by independent uniform physical message answers
and starts, and use the identity exchange. This completes a
probability law since the live part has mass u.

At fixed b,r,H specialize the very channel of §2 to the opening
function and framed answers i(l,H l). By
[ReaderService §§2–3](ReaderService2752.md#3-synchronization-at-all-suffix-indices)
the suffix with tape e(t) = BitVec.ofFin (d(4+t)) has the same
processed histories after removing the four initial reads and
unpacking issues. The fixed query 255 has the same background
reply even at its first later occurrence. Repeats, sign padding
and halted steps keep their clock positions. In particular the
suffix length is N = q−4 and its fourth family acts at the same
queries as in the full reader.

Let f = 2^−128. Use T for suffix fees and η for **one** indicator
of signal or any suffix mark. Extend both by zero off usability.
By [terminal replay](ReaderService2752.md#5-actual-terminal-reward)
the integrand of tables at M is 4f+T+η. The mark and fee use the
core with otherBad cleared, the signal the original core, and the
fee is added even when the signal holds. On this joint law,

    expectedValue λ amount
      = ε + Σ_(k,b) λ(k) ξ_k(some b) aᵦ
      = ε + Σ_b w(b) E_(πᵦ)[4f+T+η]
      = ε + 4fu + E[T+η].                                             (3)

The first line uses the unusable charge and zero tag weights there.
The second uses (2) and unfolds both tabulations. These are finite
sums, including when the value type is ℝ≥0∞. In particular (3)
does not require a conditional installed-table law given a source
key.

## 5. Destination and top

Use (3) **after** summing away k. For fixed z average the full
selector and H. By [raw_ev](../../src/Uniform2754TransportBottomDriverOuterRawLaw.lean)
on assignment indicators this yields the uniform physical message
table for each decoder. On support decoding its entries recovers
H. The independent 92-bit starts complete the high salt bits.
On unusable z the direct draws give the same physical kernel.
Thus the pre-exchange marginal of ReaderMixture §2 extends to all
message and salt addresses jointly with secret, ρ and private tape.

For exchange, use exactly [ReaderMixture §5](ReaderMixture2752.md#5-exchange-and-conclusion).
Fix the exterior, physical placements, prescribed values, selectors,
starts, options and tape prefix there. Sum over **all** leaves with
that exterior, omitting normalized copies of the old free words.
The mask and carry agree throughout each such fibre, so SF and ST
multiply each completion by the same weight. The free physical
words and e are independent uniform conditionally on the exterior.
The chronological swap is invertible because the schedule is
determined by the strict prefix and addresses never repeat. This
preserves the whole installed marginal after forgetting the spare
tape. Keep the original e for the service. Evaluate T and η on that
original service, with no recomputation on the spare tape. The destination now supplies the
installed trial including its honest-test coordinates.

Apply [ReaderPath §1](ReaderPath2752.md#1-statement) to this draw.
Its live fee partitions and residual estimates use the same service
on the original joint weights. Neither the source key nor the
successful honest test is held fixed across those partitions.
For X the honest successful counted win on the installed trial,

    E_inst X ≤ ε + E[T+η] + δ + 6N f²,
    δ = 2^−1500 + 3115008 · 2^40 f ε.

By [ReaderTop §1](ReaderTop2752.md#1-from-the-experiment-to-a-retained-installed-win)
honest deletion under Completeness and the installed change of law
give win a Q ≤ f + β E_inst X, where
[β = biasFactor](../../src/Rates.lean) is 1+2^−80. We have 6N f ≤ 3
and 4ε + δ/f < 2^−97 < 1−1/β by ε ≤ 2^−160. Hence

    f + β(δ + 6N f²) ≤ β · 4fu.

Adding β times the common nonnegative term ε + E[T+η] and using
(3) proves top with precisely the amount of §3. The
[endpoint check](scripts/ReaderTop2752.py) verifies the scalar
inequality. The finite preparation and tags are chosen separately
for each a,Q, before selecting either quote.

This closes the common-preparation step on paper conditional on
the cited local results. In particular a Lean instance still needs
the physical rows and first-pass facts, the two-table construction
with the fourth family, timed service and terminal identity, the
path estimate and honest input. The cancellation (2) alone cannot
replace any of those proofs.
