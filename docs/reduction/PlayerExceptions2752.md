# The four player exceptions at 2752

## Scope and price

Under the joint experiment and identification hypotheses of
[Machine reader §§2–5](Uniform2754WorkerThreeMachineReader.md),
the **additional sheet charge is 0 µG** for each of the four cases
below. This is an incremental statement. Input fees, marks and the
exceptional linked orders all have costs. They enter the same
`Reader2752.top` comparison, through the existing readout and its
initial four fees. There is no new entry in the hm, hr, hcol or hh
columns of §6.

The paper proves a retained-win comparison. In particular it does
not give four unconditional bounds for arbitrary predicates passed
to [Descent](../../src/Uniform2752PlayerPathCases.lean).
Here is a precise guarded version sufficient for that comparison.
Use the usable part of the draw (the indicator U in Machine reader),
and count its suffix on the **service**, through verification.
On the unusable part charge one as in §4.2. Below f = 2⁻¹²⁸.
Row numbers refer to [actionTable2752](../../src/Uniform2752FinalPExtMeterRates.lean)
with the choices of Machine reader §4.1.

| Case | Existing payment | Extra µG |
|---|---|---:|
| InputEv | Live suffix fees in T, rows 1, 2, 7, 8, 9, 10 and the applicable seed fees in 6 | 0 |
| OutputHit | One union η with the core signal, rows 1–5, 7–10 and linked rows 11–13 | 0 |
| UpperFail | Exceptional linked orders Bₗ within the four initial fees. After the input and mark exclusions there is no further failure on the compared win | 0 |
| InactiveVerify | Impossible after those exclusions and the upper identification | 0 |

## Where the implications hold

[Issued leaves §§4–5.2](Uniform2754WorkerThreeIssuedLeaves.md)
starts with the terminal public key on an accepting trace. Exclude
the exceptional links Bₗ, live input hits and marks. The key calls
identify the ordered pair and opposite operand. Working down a tree,
the ordered joins identify the children and the tip fixes the nonce
and last triple. At the known endpoint the last-three coverage
forces a final chain step. Its first read had to be open, since a
hidden genuine input hits and a free match marks. This supplies an
earlier processed active issue before using its screened word.
Recover the cuts and carry. The judge's prescribed accepting packet
is the selected one because the first acceptance ends that search.
This identifies the incoming operands for the next tree. At HT0 it
gives an active issue at the submitted place and identifies the
actual draw packet. Use the corresponding address and argument
identifications of [Issue log §6.1](Uniform2754WorkerThreeIssueLog.md)
and [Deep read §6](Uniform2754WorkerThreeDeepRead.md).
Thus one may take UpperFail to cover Bₗ and InactiveVerify false
in the guarded implication. Equivalently gate the literal failures
by the compared win and absence of input hits and marks. Their
union is then contained in Bₗ. A first inactive **issuing** sign I
is a separate prefix case in [Launch price §§3–4](Uniform2754WorkerThreeLaunchPrice.md).
Its estimate does not price an arbitrary inactive verifier place.

## Guard the implication before summing

In [pay_cases_keep](../../src/Uniform2752PlayerPathKeep.lean)
Keep guards the sign split but the descent premise still quantifies
over every sample. A service after a differing reply need not be
an actual log. Also the bare existential digest event on a discarded
sample need not be a signal. Use the following variant of the
pointwise proof inside `pay`. It changes the premise and the final
event used for payment. It does not infer the unguarded premise.

Write G for Keep, positive real weight, absence of the earlier
paid prefix cases and agreement at every prefix through n. The
guarded premise (DescentK) used here is

    G → 0 < w (Run p t x n) →
      InactiveVerify ∨ UpperFail ∨ InputEv ∨ OutputHit ∨
      Scan2754P.event P xs y.

The second antecedent follows from G by terminal agreement. In
particular no implication about a service after divergence is
needed. To obtain G in the pointwise proof proceed as follows.

1. Discard samples outside Keep or with nonpositive real weight.
   On the rest, pay the union of serviced input hits and indexed
   common-prefix input hits once. Include in the latter only
   witnessed tests on the common prefix. Each is then a test on
   the service at the same index. Separate the genuine player forms
   of [Player path §§4.2–5](Uniform2754WorkerThreePlayerPath.md)
   into the list event IGen, whose mean is bounded by f times the
   mean first-read count J. Exclude those forms from the other
   input counts when using J.
2. Outside these cases compare commands by induction up to n.
   At a first differing step use the done, ask and sign split of
   [PlayerPathReal](../../src/Uniform2752PlayerPathReal.lean).
   Done cannot differ. A genuine ask gives IGen by `gen_list`,
   another differing ask gives the indexed input by `Coupled`.
   A differing sign gives the guarded sign split. Use the compatible
   openings and grants of Machine reader §5.1 to exclude higher
   unavailability on the remaining active prefix, and pay I for a
   first inactive issue. This uses the retained budget and actual
   reply hypotheses there. With no such step every prefix agrees,
   including the terminal state, so the service weight is positive.
3. Now invoke [player descent](PlayerDescent2752.md) **only here**,
   with the synchronized tape, actual successful verification,
   prescribed replies and common core supplied by §5.1. Pay Bₗ
   or a mark if present. Otherwise the identification above and
   lower descent give the event at the submitted digest with the
   terminal sd list. By [Issued leaves §§5.3–5.4](Uniform2754WorkerThreeIssuedLeaves.md)
   and Issue log §6.1, the signed case contradicts a counted win by
   byte binding. In the other case the event gives the core signal.
   Thus in the summed bound take B to be **marks or signal**.
   No unconditional inclusion of the raw event in the signal is
   used.

If the guarded variant keeps the old B expression (OutputHit or
raw event), there is an equivalent way to obtain the upper bound.
Use the sample-dependent list argument of the player inequality.
Take xs = c.sd on G with no Bₗ, serviced input or mark, and xs = []
elsewhere. This affects only the argument of the comparison event,
never the service or the reward. On G outside that smaller set one
of the four exceptions already holds. On the smaller set the event
implies signal by step 3. Elsewhere
[gathered](../../src/Uniform2754FinalPEvent.lean) is empty and
[onSet](../../src/Alias29ExternalEvent.lean) requires a guard witness
in that empty type. Thus this B is pointwise at most η on usable
samples, even when the comparison theorem sums B unconditionally.

Each paid indicator dominates the retained weight on its case
since the weight is at most one. This proves the needed pointwise
inclusion with IGen before applying the list count. This argument
requires the stated joint law, prefix and verification hypotheses.
Missing tape, unsupported prescribed replies or arbitrary higher
unavailability have no generic zero-cost rule here.

## The suffix and the four fees

[Issued leaves §§3.3,6](Uniform2754WorkerThreeIssuedLeaves.md)
and [Upper law §6.2](Uniform2754WorkerThreeUpperLaw.md) pay live
inputs even on skipped prescriptions. Ordinary deep and quarter
use row 2, (45,33) and (45,34) use 8 and 7, seed forms use 6,
chain starts and interiors use 10 and 9. Middle uses row 1 with
γ′ = (1+2⁻⁶⁰)γ, γ = m/(1−24m). Keep the player part f J inside
the seed allocation H₀ once. The live estimates are on their
specified fibres, before filtering by a win or prefix agreement.

Free first reads use the output side of the same rows, with no
seed mark. Owner root or join uses 3, HT join or single tip 4,
judge 5. Ordered double tips and key calls save slots on 11 and
spend on 12 and 13 respectively. Other linked orders use
[Reader links §4](Uniform2754WorkerThreeReaderLinks.md) and
Issued leaves §4. The latter errors contribute at most 6 N f².
The mark union with the signal is already in the reward 4 f + T + η.

In the notation of Machine reader §§5.2–5.3 the input estimates
including the separate issue comparison cost at most

    E[H₀ + H + γ′ Z + f D⋆] + δ ≤ E T + δ.

Here H₀ includes the player estimate, H is upper input, Z counts
live middle tests and D⋆ counts suffix asks at the special address.
With usability probability u, the same sections give

    E X ≤ E_keys amount − 4 f u + δ + 6 N f²,
    4 f u > f/β + δ + 6 N f².

This pays the exceptional links and the deletion together, leaving
zero additive loss. All service estimates use the original joint
draw. The restriction to synchronized wins occurs only in the
pointwise implication.
