# Assembling the reader at 2,752 bytes

## 1. Statement and status

Assume images2752.Completeness and the physical inputs below.
For every adversary a and budget Q with 380724 ≤ Q and Q−2 ≤ 2^127,
construct [Reader2752 a Q](../../src/Uniform2752SecurityImages2752.lean)
on one family of rows and a single amount function. Below is a
**conditional paper proof**. It gives the all-key fields, including
the row record, and combines the two averages. It requires the
local execution, exchange and path hypotheses specified below.
I have no unconditional reader witness.

Here are the remaining inputs of [security_inputs_bands](../../src/Uniform2752SecurityInputsBands.lean)
on main at `bb4f80203`, excluding the heavy inputs and the joint band.

| Input | Status | Supplier or gap |
|---|---|---|
| Fact (RankStepHoldsNarrow sharedEBank) | Lean | Import [RankSlicesAll](../../src/Uniform2752FinalPProductRankSlicesAll.lean) for rankStepHoldsNarrow_fact. Use its instance independently of the older split in security_inputs_certified. |
| R | Missing | Conditional construction below. |
| hkg | Paper | [KeygenCallFloor](KeygenCallFloor2752.md) counts calls. [KeygenFloor](../../src/Uniform2752KeygenFloor.lean) has a conditional prefix supplier. Its unconditional compression count alone does not give the call count. |
| F, hF | Choice, reflexivity | Set F = 106402/100. |
| retain | Missing | [RetainRoute](RetainRoute2752.md) gives the band allowance. [RetainReplay](RetainReplay2752.md) uses the larger Fold allowance. |
| L, hL | Choice, reflexivity | Set L = 1144. |
| late | Paper | [EndToEnd §3](EndToEnd2752.md) and [LatePort](LatePort2752.md) give 1198008721 ≤ 1144·2^20 ticks. The twelve-case port is specified there. I have not verified a compiled assembly. |

For retain, using [RetainedTerminal](RetainedTerminal2752.md) and
the small-load comparison of RetainReplay with their hypotheses
leaves 1064.02 − 103.713903664 − 65.841676077 = **894.464420259**
for the installed direct loads 9–28. The extra 0.123 is already
allowed separately by naturalRetain. It cannot be added again here.
The alternative splits in [BandRebalance](BandRebalance2752.md)
use a different balance or theorem.

## 2. Rows on arbitrary arguments

Use one enlarged domain D as in [ReaderTop §1](ReaderTop2752.md)
and [ReaderExchange §1](ReaderExchange2752.md). Take the union of
runDomain2752 a, all required machine and service footprints and
the complete classes for the following placements. The domains are
finite by the finite program footprints, finite indices and bounded
service horizon. Form the union before sampling. This supplies hDm
by inclusion.

Use layoutDeep D and the normalized chain coordinates of
[ReaderComparison](ReaderComparison2752.md). Within each chain
class put the prescribed answer at a fixed distinguished query.
Physical placement moves it to the actual packet and sends the
ordered complement to the ordered complement. At fixed secret and
raw coefficients the earlier classes determine the chosen packet
before this permutation. Induction recovers the packet from the
already inverted classes, so this is a bijection, even when answer
values repeat. The distinguished coordinates in the source table
can be read on every argument without inspecting a coefficient.

Take the four functions Ut, Us, Ub, Uo constant in the raw table
and secret, using [MachineReader §2.1](Uniform2754WorkerThreeMachineReader.md)
with that endpoint extraction. Keep the physical placement for
the destination. At an upper address use the tagged input e,
including its carry, and a disjoint disabled tag. Put in zeros
exactly the **enabled** pairs of input and whole block witnessing
a completed zero return in a successful sign, including earlier
paid visits. Take the union over all witnesses. At an owner use
the address and incoming carry, with the default when unavailable,
the restriction to the normalized block, and the isolated exit
test of [Rebase §4](Uniform2754WorkerThreeRebase.md).

Agreement on the fixed class preserves all extracted endpoints.
The record partition of [UpperLaw §3](Uniform2754WorkerThreeUpperLaw.md)
then gives the same higher record whenever its block agrees.
Inducting down the rows proves enabled_hi, e_hi and t_hi on the
respective higher sets. The owner block lies in its fixed set,
giving nb_F. These arguments require the classification and record
rules on arbitrary arguments, including the frozen and disabled
cases. No successful sign on the argument itself is required.

### First passes

For [ft, fs, fb, fo](../../src/Uniform2752MaskFirstFacts.lean)
split each block into the ordered judge queries and their complement
by the address calculation in MachineReader §2.1. Use the prefix
on the complement and compute the ordered distinct pair list there
as in [LocalRows §§1–5](Uniform2754WorkerThreeLocalRows.md). At a
disabled upper address use short = false, initial indices and carry
zero. The list exists by [offers_lt](../../src/Uniform2752MaskRows.lean).
Here UpperFacts.issue has **no enabled hypothesis**. It holds because
the disabled tag never occurs in zeros, even at an arbitrary block.

For enabled inputs the short bound uses the uniform replacement
block. On a nonshort prefix the list embeds before the judge replies
are read. If its scan issues, a purported zero witness would have
the identical input and replacement block. Apply the first-pass
argument on that witness through the decisive offer. Its return
would be one, a contradiction. This deals simultaneously with all
zero witnesses. At an owner there is a separate positive conclusion.
The same prefix has to yield a finite exit at one in the isolated
routine on the supplied normalized block, even if no actual sign
visits this owner. Agreement just on completed successful calls
would not imply this field.

Thus the specific execution input here is the initialization and
individual transition premises preceding LocalRows §1 through a
decisive first pass, including the isolated owner and callback
resume. The proof does not require global termination. With these
facts law_of_facts gives Laws for the actual productFail F₀ under

    λ = avgKeys nu (Experiment.original D).

In particular ε = Pr_λ[¬usable F₀] ≤ 2^−160. Set u = 1−ε.

## 3. The joint law for rows and comparison

Write k=(ρ,(sk,y)). For the record field one may take B₀ to be
the product of the four types of predicates on addresses. Define
record k as the four W decisions on y and let bt, bs, bb, bo
project and evaluate. This proves rec_top through rec_owner for
**every** k. Here are the additional properties needed to use the
same data for the physical argument.

Take the exposed record B of UpperLaw §5.1. Define keep by evaluating
the four decisions there. On an upper success cylinder disjointness
from any zero with the same input and block gives false. On a
singleton the whole block is known. Disabled cases use false.
Owner decisions are the complements of the normalized success bits.
Consequently free completions give identical decisions. The
existential extension in field collapses by [W_congr](../../src/Uniform2752MaskUpperWitness.lean)
and own, and the [owner](../../src/Uniform2752MaskOwnerWitness.lean)
has the same property. The clearance test uses the higher
decisions. Thus the product mask, strong and usable all factor
through this smaller B₀. In particular, this argument needs no
interface from a separate record branch.

Write z for a finite preparation including the source assignment,
auxiliary placements and independent player coins, of mass p(z).
Require the three block laws in ReaderExchange §1. At fixed ρ,sk
each upper cylinder fixing h out of m words has weight
2^(−256h) and completion weight 2^(−256(m−h)). A singleton is the
case h=m. Each assignment belongs to its partition atom once.
For a projection fibre of size r>0, selection with mass r/2^256
followed by a uniform member gives 2^−256 per word. Given the
bank the owner change of base permutes coordinates. Multiply the
conditional block probabilities in placement order, including
independent placeholders and unused originals. This gives

    Σ_(z:K(z)=k) p(z) = ν(ρ) / (|SecretKey| · 2^(256|D|)) = λ(k).

Push z forward to (K(z),B(z)) for joint. This identity gives
joint_fst and the preceding decision argument gives rec_keep on
support. This proves RowsPremise under the stated block laws.
The fine record containing all read cells is unnecessary here.
In particular the equality does not reveal all judge replies.

### A single conditional experiment

Let q=Q−2, M=2^40 and f=2^−128. At a supported usable k take
tags (z,i) where i is the selector of decoder representatives.
If s_z is its rational law, put

    μ_k(z,i) = 1[K(z)=k] p(z) s_z(i) / λ(k).

The displayed source mass and Σ_i s_z(i)=1 normalize μ_k.
Use ShrincsGolf.Message for Msg and a common finite coin type C
consisting of an optional dependent tag (k,z,i) paired with the
fair q-word tape. Give unmatched tags zero weight. At other keys
put unit tag mass at none. Use the physical scan input with
oth = pure false and the projected player of [ReaderService](ReaderService2752.md)
at matching tags. Use a quiet input and stopped player elsewhere.
There is a supported usable key since ε<1, so its carry can be
used for the default. Fix all of this before selecting a quote.

For matching tags use the strong game if strong, the wide game
otherwise. Write T_M for tables at lifetime M with this game,
the matching decoder law and the terminal reward of that player.
Set n and gap identically zero. Set

    amount(k) = E_(μ_k, fair q) T_M      on supported usable keys,
                0                        on other usable keys,
                1                        on unusable keys.

Given the safe tree, valid policy and total timed family of
[ReaderComparison §§1–2](ReaderComparison2752.md), its inequality
(1) applies at each tag for every allowed lifetime and row.
The permitted shorter lifetime has the same terminal core after
q steps. Use the strong decoder in the strong case. Otherwise
the negative strong test and usability give the rare decoder
and the extra rareCost term is zero since the exponent is zero.
Averaging over μ_k and expanding the paired coin gives main
and rare of [Comparison](../../src/Uniform2752FinalPAveraged.lean).
At zero-mass usable keys use nonnegativity. The other field is
equality. This supplies cmp without conditioning a price row on
a service outcome.

## 4. The remaining expectation

On a live tag sample the tabulated starts and options of T_M
independently of the fair tape with the indicated product law.
Use the service synchronization and terminal replay of ReaderService
§§3–5. The readout is 4f+T+η, with T the suffix fee and η the
indicator of signal or suffix mark. Give T and η value zero on
unusable outcomes. Multiplying μ_k by λ(k) recovers precisely
p(z)s_z(i) on its fibre. Summing the same amount as in §3 gives

    E_λ amount = ε + 4fu + E(T+η).

For the exchange change the conditioning. Forget the key by the
preceding cancellation. In each preparation fixing the schedule
require the free words outside genuine seed requests to be independent
uniform given the exterior, as in ReaderExchange §2. In particular
do not condition on y. The mask and carry are fixed on these
completions, so including the selector and option draws does not
reweight them. Split the fair tape into four initial words and
a suffix. On this fibre the suffix exchange with its spare tape
preserves the joint uniform law by ReaderExchange §3. On unusable
outcomes use the unchanged physical trial. With the pre-exchange
installed law, summing out the spare tape gives the installed
marginal jointly with the secret and player coins. This must
include the honest test coordinates.

Let X be the retained installed win and β=1+2^−80. Using the
honest failure and change of law in ReaderTop §1 first gives
win(a,Q) ≤ f+β E_inst X. Use its §§3–4 path cover and price tests
on the above joint sample, including the [player residual](PlayerResidual2752.md).
Put N=q−4, δ=2^−1500+3115008·2^40 f ε. They give

    E_inst X ≤ ε + E(T+η) + δ + 6N f².

These are aggregate tests. In particular the partition for a
hidden seed estimate cannot fix the full k used to define μ_k.
Since 6Nf ≤ 3 and 4ε+δ/f < 1−1/β, the total debit
f/β+δ+6N f² is at most 4fu. This proves top for the very amount
used in cmp. Construction at each a,Q now gives R conditional on
the inputs above.

## 5. Where the construction stops

Use this implication inside the last argument of
[images2752_certificate_of](../../src/Assembly2752Limits.lean).
That argument supplies Completeness for the deletion in ReaderTop
§1. The band theorem alone does not supply it. There is no appeal
to security in constructing the reader.

After the layout, deterministic list construction and short count,
the first execution implication in ft is UpperFacts.issue at an
enabled top address. A share estimate on
the sampled row cannot fill it. It quantifies over each replacement
block. It suffices to verify the following narrower simulation.

* Start from any completed zero witness allowed in zeros. Compute
  the first list from its input and the nondraw part of that block.
  On a nonshort list follow only the prefix through the first
  decisive scan result. On each continuing callback require cursor
  restoration, the same stored entries, and the prescribed remaining
  offer and refusal counts. On issue require a return of one.
* Apply [LocalRows §§4–5](Uniform2754WorkerThreeLocalRows.md).
  The prefix through that offer exists by the supply induction.
  A different completed return on the same witness is impossible.
  This restricts the upper execution check to witnesses despite the
  universal quantifier in issue. It does not restrict the short
  probability estimate. The isolated owner case still needs the
  arbitrary-block assertion in §2.

Here is the precise induction for this reduction. Let m be the
number of offers remaining and r the number of refusals remaining.
Maintain agreement of the unconsumed list with the suffix in
[exhausted](../../src/HonestRetryTape.lean) and equality of those
two counters, initially the layer offer count and 14. If exhausted
is false, m and r are both positive. LocalRows §4 supplies the
next ordered pair and keeps the duplicate flag clear. The reply
is the same 256-bit word at this pair. By [DrawJudge](../../src/Uniform2752DrawJudge.lean)
the acceptance and matched refusal tests agree. On issue the
clear duplicate flag and first-pass mode take the accepting exit
even if m=1. A skip leaves (m−1,r) and a retry leaves (m−1,r−1).
In either continuing case the recursive exhaustion test is false,
so neither resulting counter is zero. The callback restoration
gives the induction hypotheses with smaller m. In particular no
execution claim after a terminal refusal, a depleted list or a
second pass is needed. This proves the required finite prefix
implication given the stated transition effects.

The [selection](Uniform2754WorkerThreeSelection.md),
[upper](Uniform2754WorkerThreeUpperInputs.md) and
[lower](Uniform2754WorkerThreeLowerInputs.md) notes give instruction
arguments. In applying them one must use the local steps that
precede a return, since the selection conclusion starts with a
return of one. I have not independently established all those
machine premises. In particular, using that conclusion on a zero
witness would assume the desired result.

Even accepting the local steps, the remaining physical checks are
the record mixtures and free-completion law in §§3–4, the timed
service and replay on the same preparations, and the path and
price tests of ReaderTop §§3–4 on that law. The individual
conditional results do not quantify over interchangeable choices
of preparations. For example, two independent fair bits can model
the old free word and the tape word. After conditioning on the
first bit the identity exchange and the swap have different
destination laws. Thus the key conditioning for cmp cannot be
retained in the exchange proof for top.

The [local tests](scripts/Uniform2754WorkerThreeLocalRows.py),
[finite exchange](scripts/ReaderExchange2752.py) and
[scalar debit](scripts/ReaderTop2752.py) check parts of these
arguments. They neither derive the machine premises nor certify
the unconditional reader.
