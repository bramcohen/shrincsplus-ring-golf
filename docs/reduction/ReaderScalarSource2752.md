# ReaderInputs from a scalar payment bound

## Approach

Work directly at ReaderInputs in Uniform2752FinalAssembly2752. The earlier
[pooled budget](ReaderPooledBudget2752.md) retains the installed walk and
eliminates internal accounting fields. This proposal instead separates the
target experiment from the source of payment. The two need only agree on a
rational bound. The source side can use paid step and mark probabilities.
It need not realize the full joint law of the observations on a second
copy of the experiment.

Fix the adversary, Q and all the row, domain, factor, tag and physical
panel fields. In particular the same panels must work for the whole proof.
The unknowns here are Ω, Usable, X, fee, η, bounds and transfer, including
the finite nonempty instances for Ω. All formulas refer to the definitions
in the certificate at 27a27266fd559fc0e69faf16868556efc6853f16.

## Estimate

At fixed rows and panels the change in the inequality is exactly zero.
The estimated added price is zero μG. The kernel needs generic finite-sum
identities and inequalities. No evaluation over a concrete secret-key
space, rational denominator or full observation tape is intended. The
time and memory of proving the actual probability bound are unknown.

### Measured import costs

The baseline uses fd9c27ff721fab7e5b86e1c5c6ff03b93525a128 with the five
Uniform2752Certificate modules Live, OwnerWalk, Price, Reduced and Walk
from the RL-49 commit above. Root declarations are certificate_reduced,
images2752, images2752_signature and images2752_bytes in the reduced
certificate and Images2752. Each alternative adds independent declaration
roots listed in the replay. The measured R4 bytes are sums of emitted
UTF-8 lengths after declaration shaking at 17953096b66545ace60eec520c5f2be8699db627,
before later packing. Use only the reachable graph for each run because
the shaker scans namespaces in the entire graph it receives.

| Root set | Measured R4 bytes | Measured growth | Estimated packed growth |
| --- | ---: | ---: | ---: |
| Control | 60,472,004 | 0 | 0 |
| Row-seven winner and LogReader adapters | 64,319,435 | 3,847,431 | 3,083,070 |
| Scalar with existing reader wrappers | 63,074,246 | 2,602,242 | 2,085,260 |
| Scalar with prepared_direct and physical panels | 60,835,263 | 363,259 | 291,091 |

The estimates use the RT-14 ratio 47,633,289 / 59,442,634. Relative to
the winner roots the last row avoids a measured 3,484,172 R4 bytes in
this comparison. It still adds to the conditional certificate. No size
credit against RT-14. The ten excluded tables, proof of the actual bound,
new assembly declarations and their possible additional dependencies
are outside the comparison. No gate or successful elaboration is implied.

The two scalar rows keep the installed experiment score lemmas. The
larger one also imports the existing reader_rows and tag and panel
wrappers. For the smaller one, use TagLaw.prepared_direct with a unit
coin and Block.finish, and supply a ReaderLeaf directly to panels.
Move the short reader_rows construction to a module with only its own
imports. Its record is the tuple of four row predicates, its joint law
pairs each key with this record and keep is the identity. The proof is
by projection and support of map. Its new cost is unmeasured. Reusing
the current wrapper module instead would invalidate the smaller forecast.

## Worked argument

Write C for castQ, B for biasFactor and F for productFail on the fixed rows.
Put e = lostMass F T and d = debit (Q−6) e. By lost_nn and lost_small with
the representation and law_of_facts, 0 ≤ e ≤ 2^(-160). Thus d ≥ 0.
The exact debit is

    d = 2^(-1500) + 3115008 × 2^40 × floorQ × e
        + 6 × (Q−6) × floorQ².

Define R in the extended nonnegative reals by

    R = Σ b, C(T.w b) × restAt F T Q (slots T a Q panels b₀) hu b.

A default tag b₀ exists by active_exists as in physicalReader. The
definition of restAt reads only slots (some b), which reduces to the
slot of panels b regardless of b₀. The same holds for gameAt and optionsAt.
This independence does not extend to the unused slot itself.

The unknown fields exist if and only if some rational p ≥ 0 satisfies

    C(p) ≤ R,                                                      (S)
    logWin a Q ≤ FAILURE + C(B) × C(e + p + d).                    (T)

For necessity choose any default tag and apply its GridBounds. Let y be
the gridMean of fee + ind η. Divide path by |Ω| × 2^128 × 2^128, positive
by nonemptiness. Substitute count to get gridMean X ≤ e + y + d. Set
p = max 0 y. Since C is the positive-part cast, C(p) = C(y). The source
field gives (S). Monotonicity and transfer give (T).

For sufficiency write e = n/t with natural numbers n ≤ t and t positive.
Use Ω = Fin t and Usable ω iff n ≤ ω.val. The unusable subtype is equivalent
to Fin n by preserving the value, with inverse using n ≤ t. This proves
count even at n = 0. Set

    X ω a' s' = e + p + d
    fee ω a' s' = p
    η ω a' s' = False.

The mean of a constant is that constant. Hence source follows from (S)
for every b₀, and transfer from (T). Expanding d and multiplying the
constant score by t × 2^128 × 2^128 makes path an equality. There is no
pointwise score cap or relation between Usable and fee in GridBounds.
These witnesses are only for ReaderInputs. They do not implement
ConcretePopulationSpec or RemainingReaderHypotheses.

## Equivalent bound without auxiliary rationals

The [suggested direct use of prepared_top](https://github.com/bramcohen/shrincsplus-ring-golf/issues/629#issuecomment-8296580405)
leads to this condition in the extended nonnegative reals.

    logWin a Q ≤ FAILURE + C(B) × (C(e) + R + C(d)).              (3)

The pair (S), (T) implies (3) by monotonicity and additivity on
nonnegative arguments. The converse also holds for the actual experiment.
By ShrincsGolf/Security.lean, SignerLog.sub.securityExperiment a is a
ProbComp (Bool × Nat). Let w be Alias29External.chance applied to this
experiment and the event that the Boolean is true and the count is at
most Q. Then w is rational and nonnegative, and chance_ok with
probEvent_eq_ev_ind gives logWin a Q = C(w). Put f = floorQ. By
failure_floor, FAILURE = C(f), and by Rates, B = 1 + 2^(-80) > 0.

The least feasible p, if any, is

    p₀ = max 0 ((w − f) / B − e − d).

Indeed (T) is just w ≤ f + B(e+p+d), using the order embedding of
nonnegative rationals. Hence p₀ satisfies (T) and is minimal among
nonnegative witnesses. When p₀ is zero, (S) holds. Otherwise
w = f + B(e+d+p₀). Substitute this expression in (3), distribute
multiplication over addition and cancel the finite C(f+B(e+d)).
Cancel the positive finite factor C(B) to obtain (S) for p₀.
This also works if R is infinite. The proof does not take a rational
approximation to R or require slack at equality.

Consequently the unchanged ReaderInputs argument of certificate_reduced
can consume (3). A different consumer going directly to LogReader can
apply prepared_top with installed = common + C(d) and path by reflexivity.
It still needs the row factorization when passing to LogReader.ofRecord.

## How to supply the two inequalities

An exact rational x is already available. Use scope, installationSeed
and scope_request **from SignLogCompleteAssembly2752** with the same
extra set in all three terms. Put D = scope a extra, σ = installationSeed
and sites = scope_request a extra. Then set

    x = umean SecretKey (fun sk =>
          lawAt D σ sites sk (keptAt a Q D sk)).

The definitions of lawAt and keptAt here are from CappedGrid in
SignLogInstalledGridMean2752. Its installed_eq states that the installed
experiment has value C(x). Substitute this into scope_retained_transfer
from SignLogCompleteAssembly2752. This proves

    logWin a Q ≤ FAILURE + C(B) × C(x).

No extra loss or independent private coin approximation is needed. The
score includes the failure test and the capped signer. Take
p = max 0 (x − e − d). Then (T) follows by monotonicity. This choice
avoids assuming R is rational. The gap for this sufficient route is
exactly (S) at this p. The converse proved above permits any feasible p
and does not assert that this particular sufficient choice is necessary.

For the rows use log_book_sub followed by scope_log to obtain hb, then
paidBase hb input, its four fact proofs, reader_rows and fixedFactors
with constant unit key. tagInputs2752 gives the tags with rep_tags,
hu and full. The input, selector and projection must be chosen to support
(S). Mere existence of a default projection does not show that it pays
the required amount.

For (S), let b range over the live tags. Use panels_service for a calm
service and write μ_b for its atomLaw using the corresponding game and
options. For an atom y, choose a mark predicate H_b(y) implying marked
and a set P_b(y) of suffix indices such that

    floorQ × |P_b(y)| ≤ rateSum_b(y).

For a row-seven desk the fee set of ReaderRow7Suffix2752 is one candidate
under the bid and capacity hypotheses of row7_covers. A chosen mark still
needs a visibility proof. The pointwise payment obeys

    C(floorQ) × |P_b(y)| + ind(H_b(y)) ≤ bill_b(y)

where the indicator on this line is in the extended nonnegative reals.
Indeed each component is bounded by its corresponding term of terminalPay
using the suffix cast-sum inequality and the implication to marked.
Equivalently apply ServiceTag.charge_bill, distribute C over the
nonnegative terms and cancel the finite common C(4 × floorQ).

Take expectations using ServiceTag.bill_mean. Expand the cardinality as a
sum of indicators over Fin ((Q−2)−4). Interchanging the finite sums gives
the following sufficient inequality for (S).

    C(p) ≤ Σ b, C(T.w b) ×
      (Pr_{μ_b}[H_b] + C(floorQ) × Σ j, Pr_{μ_b}[j ∈ P_b]).

No step independence is used. An index is counted at most once because
P_b is a set. The mark term occurs once per atom, even if several offers
are marked. The weight outside the parentheses is the unconditional tag
weight. Renormalizing it to sum to one would overstate the available mass.

## Removing randomized selection at fixed keys

Fix the row functions and let λ be avgKeys nu (Experiment.original D).
For this argument the permitted panel type is fixed. If the candidate
panels come from ReaderLeaf, keep that restriction throughout. For a
usable key k and a panel P let r(k,P) be its restAt value with the paid
slot built from P. This is well defined because restAt reads only that
slot and F k. The usability proof is irrelevant by proof irrelevance.

Every representing T has the same mass at each key, since rep specifies
its nonnegative rational cast. Its live keys are precisely the usable
positive-mass keys by hu, live_pos and full. The quantity e is invariant
as well, by applying the representation to the unusable indicator.

For each live key k, the finite set of tags b with tagKey b = k is
nonempty because tag_mass gives its positive total weight. Choose a tag
b(k) maximizing r(k,panels b) on this set. This is a finite maximum even
if an extended value is infinite. Then

    Σ_{b over k} C(T.w b) × r(k,panels b)
        ≤ C(T.mass k) × r(k,panels b(k)).

This follows by termwise monotonicity, factoring out the maximum and
using tag_mass. Grouping by key is a finite sum over the image of tagKey.
It needs no enumeration of the entire key type. Therefore a single panel
per live key suffices whenever any randomized panel family works. The
choice is made before drawing an observation, never after seeing an atom.

For the converse use the fixed leaves of prepared_direct with one-point
selector at each live leaf, assigning the chosen panel for its key. The
total tag weight at that key is preserved. Each term over it has the same
rest value, so the new sum equals the right side above. This proves that
optimizing over auxiliary selector draws is unnecessary for feasibility
of (3). It does not produce good panels or preserve separate couplings
that mention the old tags.

In particular a proof may average over a convenient finite random choice
of panels conditional on the key, then extract one per key. It must first
prove the service estimate for that conditional mixture. Taking a
pointwise maximum over panels after seeing a tape would exchange maximum
and expectation in the wrong direction.

## One finite comparison on the actual key law

Here is a sufficient route that keeps the installed experiment explicit.
Write k = (ρ,sk,z) with law λ. Its draws are independent, with ρ drawn
from nu, sk uniform, and z uniform on D → BitVec 256. Put

    t(k) = keptAt a Q D sk (install (σ sk) D (sites sk) ρ z).

This is the actual installation, not the unmodified table z. The λ mean
of t equals x. To see this, at fixed sk and ρ average over z. The result
is rawMean by definition. The law nu is installedDraw with the identity
continuation, hence uniform over layouts and then uniform in the selected
unpackCoefficients fibre. Its mean of rawMean is the sum of layoutPay
divided by fieldCount, using layouts_card. This is lawAt applied to
keptAt. The remaining uniform average over sk gives x. These are finite
sums, so the interchange of the first two draws needs no conditional
independence lemma. Replacing nu by the uniform raw table law would
invalidate this calculation.

For each live key choose its panel before the service is run. Write β(k)
for the rational mean of the following value under the physical atomLaw.

    ind(marked) + Σ suffix indices j, max 0 (fee of tick j on cleanCore)

Here marked includes both signal and the suffix hit, counted once.
Uniform2752ReaderSuffix.terminalPay and suffixFee give this exact value
after applying C. Each atom weight is rational by chance_ok for a singleton
event, also when a singleton has zero probability. The atom type is finite.
Distributing C over finite nonnegative sums and using bill_mean gives
C(β(k)) = r(k,P(k)). This uses a calm service. For unusable keys set
v(k) = 1, and for live keys set v(k) = β(k). Arbitrary values at usable
zero-mass keys do not affect any sum. Grouping the positive masses as above
gives C(Eλ v) = C(e) + R for the resulting one-panel choice.

The sole remaining comparison for this sufficient route is therefore

    Eλ [t − v] ≤ d.                                               (4)

All terms in (4) are rational. The point of using the same key law is that
the two payments need no bijection of observations. In particular one can
sum over the fibres of F on the finite support of λ. For each usable value
h of F, choose the best panel among the finitely many already proposed
at keys with F k = h. The selected game and decoder read only F k and the
slot, so the same panel has the same service mean throughout this fibre.
Replacing its competitors by this panel can only raise Eλ v. This
observation applies to a given finite family and does not assume a
maximum over an unrestricted function space.

For constant paidBase rows, W2752 and productFail show that F(ρ,sk,z) is
independent of ρ. Consequently one may integrate ρ out of t first and
keep the same panel for all ρ at fixed (sk,z). This does not allow
discarding ρ from install, or using a uniform average in its place.
The estimate (4) remains unproved. It is a target for a conditional
expectation argument, not a claim of pointwise domination.

## Gaps and overlap

The main gap is relating the actual rational score bound x to the weighted
mark and step probabilities on the same fixed panels. This comparison
includes adaptive stepping, the row and tag choices and the visible mark
condition. Replacing it by a named assumption does not close the reader.
A proof that still invokes S.transfer must retain its dependencies. A proof
that invokes the row-seven winner constructor retains its installed path.
The present argument does not justify removing either family from a final
package. The reached estimates and joint certificate sources are unchanged.

## Reproduction

Run `python3 tools/replay_notes.py reader_scalar_source`. The
[reader_scalar_source.py](scripts/reader_scalar_source.py) replay reads the
pinned declaration shaker on standard input, verifies its SHA-256 digest
and measures the four import graphs separately. Two further runs price
the [preselected mark construction](ReaderShiftedMarks2752.md).
