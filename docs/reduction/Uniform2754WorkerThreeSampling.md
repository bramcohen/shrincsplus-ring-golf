# Sampling an installed run and a trace together

**Paper result, 24 December.** Fix the service, opponent, horizon
Q = n+2 and the refreshed experiment in [Trace §1](Uniform2754WorkerThreeTrace.md).
For any dispatch fixed from the early data specified below, one can
sample the installed run and the trace on the same probability space.
The joint draw has the exact law in Trace (6), and its score X satisfies

    L = 𝔼 X,     mS + mW ≤ 1,     mW ≤ κ[non-strong] < 0.024063 ppm.    (1)

Here L counts usable wins without renormalizing. This proves the
first inequality of Trace (12) with b₀ = 0. It also permits the tier
estimate in Trace (13). A chunk can include unusable tables even
when it is assigned to the strong tier.

**Scope.** This is an input to the direct paper argument for
[submission security](Uniform2754WorkerThreeDependencies.md#from-one-horizon-to-submission-security).
It does not supply [HasCoupling](https://github.com/bramcohen/shrincsplus-ring-golf/blob/ce68a3ff1c531d5a5128d00f267c5d8070f39fc7/src/Uniform2754FinalCandidateSecure.lean#L53-L73).
The exterior i can include the installed packet P. The packet
is trial randomness, outside the original `RunKey`. In particular
the dispatch below can depend on P. To use the cited interface
one would have to exhibit its auxiliary law, basis, dispatch and
`Execution` and prove `GlobalHolds` for its `globalPay`.
The direct proof works with the expectation in (12) in place
of those witnesses and `Evidence`.

The second inequality of (12) still needs a replay or a bound on
the uncovered wins. In particular, equality of tiers on usable
tables does not imply equality of leaf failure sets. Section 5
gives the exact remaining test for identifying those sets with
one label per chunk.

The file links below refer to the definitions at revision
`63b993cc7d94999003015902f9c563049838c1c2`. All products used
for the table construction are finite. No enumeration of the
actual tables is needed.

## 1. Which randomness belongs to the installed run?

Let D be `book ∪ InstallGame.domain (candidateRun z) opponent`
([runDomain](../../src/Uniform2754FinalRun21.lean) 50–54). Take the original key k = (sk,x)
with law κ. Draw sk uniformly and x independently, uniformly on
functions from D to 256-bit words. Write g(k) for the four
`fixedFailures` sets on this **original** key. See
[original](../../src/Alias29ColumnReseed.lean) 15–19, [tableDraw](../../src/Alias29ColumnContest.lean) 35–36 and
[fixedFailures](../../src/Uniform2754FinalFixed21.lean) 79–81.

The following draws implement [refreshedTrial](../../src/Uniform2754FinalFixed21.lean) 57–64.

1. Draw an independent uniform 256-bit word V(m) for each message.
   At `secretAt sk m` overwrite x with V(m). The placement is fixed
   by sk and lies in D. See [renew](../../src/Uniform2754FinalResample21.lean) 15–16 and
   [saltPositions](../../src/Uniform2754FinalPositions21.lean) 60–72.
2. Draw a layout uniformly from the image of `unpackCoefficients`,
   then a raw packet P uniformly in its fibre. Write p for this map.
   The probability of a particular packet a is

       1 / (|image p| · |{b : p(b) = p(a)}|).

   Use this law even for unequal fibre sizes. Install the packet
   using `seed128 sk`. See [redraw](../../src/Uniform2754FinalRedraw21.lean) 14–22,
   [canonicalTrial](../../src/Uniform2754FinalCanonical21.lean) 69–72 and
   [read_installed and untouched](../../src/Uniform2754ImagesFill.lean) 20–32.
   The packet draw is independent and can be made before step 1.
3. Call the resulting function on D y. Apply the exclusion to
   the restriction of y to the book. Exclusion gives (false,0).
   Otherwise run `InstallGame.after` from count zero with
   `extend D ∅ y`. Use the actual remaining randomness of this run.
   The win bit W tests true output and count at most Q. It retains
   the key generation, interaction, lifetime and final verification
   tests of [after and wins](../../src/Uniform2754FinalGame21.lean) 16–23 and
   [liveTrial](../../src/Uniform2754FinalRawTrial21.lean) 55–57.

Thus L = E[1{usable g(k)} W] under this full law. There is no
conditioning on passing the exclusion, the call budget or any
intermediate observation.

## 2. Split the raw words once

Identify a [cell](../../src/Uniform2754TransportTable.lean) c in `Fin (2^512)`
with the one-block query having first field zero and payload the
512-bit representation of c. This is injective. Its `qLow` is
c modulo 65536 by [word packing](../../src/Alias29Query.lean) 65–77 and
[qLow](../../src/Alias29SrWire.lean) 45–48. The local queries are those of
[LocalKey](../../src/Uniform2754TransportIndependent.lean) 11–12. They include
both ring packets and owner-root packets. The necessary header
tests below need only one direction.

| Queries | Necessary residue of qLow | Source |
|---|---|---|
| Local ring | 231 modulo 256 | [selectors](../../src/Uniform2754TransportBottomSelectors.lean) 18–43 |
| Local owner-root | 0x0500 modulo 65536 | same |
| Frame `msg s m` | 3 modulo 65536 | [message words](../../src/Alias29ColumnMessage.lean) 13–26 |
| Salt position | 2 modulo 65536 | [secretTag](../../src/Alias29ColumnSaltAddress.lean) 14–19 |
| Packet installation | 1 modulo 4096 | [header](../../src/Uniform2754ImagesAddress.lean) 7–22 |

The last three sets are pairwise disjoint and avoid both local
sets. Frames are injectively indexed by (s,m) by
[locate_inj](../../src/Uniform2754TransportBottomDriverOuterFrames.lean) 27–35. The two installations preserve
each other's words by [noOverlap and installedMessage](../../src/Uniform2754FinalMessages21.lean)
55–69 and the placement and packet definitions.

Take as early data i the triple

    (sk, P, x restricted to D outside local queries and frames).

Let νᵢ be its actual mass, including the packet factor of §1.
For the remaining coordinates take two independent arrays,
also independent of i.

* At every local cell use a uniform 256-bit word. Put it in T at
  the cell as its unsigned integer. Fix all other entries of T
  by one exterior Rᵢ depending only on i. For example, copy the
  original nonlocal, nonframe words in D and set the rest of Rᵢ
  to zero. A packet overwrite there is also known from i.
* At every pair (s,m) use a uniform 256-bit word Z(s,m).

Use T and Z for x at the respective coordinates in D. At
coordinates absent from D the extra independent words serve only
to complete the arrays. The installed run still uses its prescribed
extension outside D. In particular this construction does not
replace an off-domain answer by a fresh random word.

This is a rearrangement of the product law of x with independent
padding. Each original coordinate occurs once. Summing out any
padding gives a factor one. Conditional on i the [table](../../src/Uniform2754TransportSum.lean)
T is uniform on Ωᵢ = `surroundings Rᵢ`, the set agreeing with Rᵢ
off the local cells. On D the installed answers are precisely the
local T words, frame Z words, refreshed V words, installed packet
words and remaining exterior x words in their respective regions.
Repeated reads use the same word. The exterior used for dispatch
need not by itself answer every installed query.

## 3. Which failure sets can change?

**Lemma.** On the original key at fixed i the branch, suffix
and top sets are constant. All four sets are independent of
the choice of Z in the pointwise sense. Thus there is a function

    g(k) = gᵢ(T) = (aᵢ(T), Bᵢ, Cᵢ, Dᵢ).                            (2)

Here aᵢ is the leaf set. There is no assertion about recomputing
the sets on the packet-overwritten table.

**Proof.** By [fails and selected](../../src/Alias29ColumnFamilyCut.lean) 19,34–37 each set
comes from a layer at a fixed sk. For a coordinate of the layer it
suffices to preserve its checks and the vector of answers read on
its tape. Indeed, expand `selected`, membership in the filter,
`Layer.mem` and `Layer.misses` as in the last two lines of
[selected_same](../../src/Uniform2754FinalSaltStable21.lean) 32–33. We prove these equalities
directly. The stronger agreement assumption of that salt lemma
is unnecessary here.

* By [sources](../../src/Alias29ColumnFamilyProduce.lean) 17–40 the checks at every level
  depend on the table through one `Ht.nd` in `carry`. At the
  three upper levels the tips depend on it through a list of
  `Ht.nd` values as well. By [Ht.stable](../../src/Alias29ColumnFamilyHt.lean) 12,53–59,94–97
  equality on queries with qLow modulo 4096 in {0, 256, 2304, 1}
  suffices for all these values. These queries avoid local cells
  and frames. The original answers in D agree by i, and the two
  `Final.table` extensions agree off D.
* At level zero [tips](../../src/Alias29ColumnFamilyComplete.lean) 15–22 use `raw` at a
  fixed representative. By [value](../../src/Alias29ColumnFamilyValue.lean) 16–29 it
  suffices to agree at all `ringQ` for its header. Each such
  query has low byte 231 by [the header calculation](../../src/Alias29ColumnFamilyFts.lean)
  12–31. Changing Z preserves these answers, including the
  common extension off D. Changing T may change them.
* Equal tips give the identical draw embedding pointwise by
  [draw](../../src/Alias29ColumnFamilySource.lean) 26–38. Its addresses lie in
  [region](../../src/Alias29ColumnFamilyLocate.lean) 11–13. At level l the destination
  residue is 4+256l modulo 4096. The other possibilities are
  0x0500 and 0x0600 at level zero, and 512+(l−1)4096 at
  l = 1,2,3, all as 16-bit headers. None is a frame. At a
  positive level none is local either. Consequently the reads
  agree for arbitrary changes of T and Z in the upper levels
  and for changes of Z alone at level zero. The owner-root
  possibility at level zero is why this argument keeps T there.

The checks and reads just obtained give (2). In particular we
have proved frame independence without exposing any frame before
choosing the game.

## 4. A common draw with the required marginal

**Dispatch exists.** For the law alone one may take
[Dispatch.fixed](../../src/Uniform2754TransportBottomDriverOuterMeterRecord.lean)
35–38 at any Q. Here is an explicit inhabitant of
[Network](../../src/Uniform2754TransportBottomDriverOuterMeterNetwork.lean)
34–42. Use the given program sizes. For
[Common](../../src/Uniform2754TransportBottomDriverOuterServiceSpec.lean)
33–40 take the given programs and opponent, zero coins
and a zero public key. Send every message to `none`.
[Fallback replies](../../src/Uniform2754TransportBottomDriverOuterServicePanel.lean)
33–35 return zero for reads and `none` for signing.

At every place take the service specification in that same
[definition](../../src/Uniform2754TransportBottomDriverOuterServiceSpec.lean)
41–49 with width [w16](../../src/Uniform2754CallsTrace.lean) 8–10,
key and fuel zero, and all lists empty. Use the constant
[request](../../src/Uniform2754CallsGate.lean) 16–21 with t = 0 and
s = range (NS 0). The [constants](../../src/Alt131.lean) 30–32
give CT 0 > 0 and NS 0 ≤ NX 0. Membership in range proves
the range condition and its cardinality is NS 0.
The [service](../../src/Uniform2754TransportBottomDriverService.lean)
18–21 has constant fields false, `none`, zero in order.
Take the [feed](../../src/Uniform2754TransportBottomDriverOuterMeterFlow.lean)
35–37 to return `none` and zero, and every
[channel](../../src/Uniform2754TransportBottomDriverTrace.lean)
20–24 to have constant fields false, `none`, zero, zero.
The two Dispatch obligations hold by reflexivity for a
constant network. This exhibits existence for the draw only.
An application needs a network with the service observations
and payments of §5.

**Rows.** To use the schedule bounds in [Trace §3](Uniform2754WorkerThreeTrace.md)
assume `fit : Fits room`, `ok : 0 ≤ room + Draw2754.gain` and
1 ≤ n ≤ 2^127. Fix the strong permitted length and row from
[strongSchedule](../../src/Uniform2754FinalSchedule.lean) 31–34,
and the weak row at length 2^40 from
[weakSchedule](../../src/Uniform2754FinalSchedule.lean) 55–59
with retry exponent zero. These are additional price premises.
The conditional distribution argument does not use a price.

**Chunks.**

Fix an arbitrary [Dispatch](../../src/Uniform2754TransportBottomDriverOuterMeterDispatch.lean) xᵢ at Q from i. Use
its entire mask K = `xᵢ.status Rᵢ T`. For j = (i,K) put

    Sⱼ = {U ∈ Ωᵢ : xᵢ.status Rᵢ U = K},
    vⱼ = xᵢ.select Rᵢ K,
    Uⱼ = {U ∈ Sⱼ : usable gᵢ(U)}.

The symbol Uⱼ denotes a subset, while T is the random table.
The sets Sⱼ partition Ωᵢ at each i. The network on a member is
vⱼ by `Dispatch.uniform`. By `exact_mask` (lines 42–53) and
[seen_same](../../src/Uniform2754TransportBottomDriverOuterMeterStamp.lean) 36–41, Sⱼ is exactly the accepted set
of Trace (5) for every game, start table and digest table.
Both the true and false entries of K are imposed.

In particular, K may depend on local cells outside D. Such
cells carry the independent padding of §2. No installed answer
comes from those padding words, yet conditioning on K may
restrict them and correlate them with other cells. Formula (6)
uses the whole padded table. In §5 and in replay check all
permitted completions or average with this conditional law.
Discarding padding after fixing K would require a separate
independence or invariance argument.

Drop all chunks with Uⱼ empty to a cemetery outcome of score
zero. In every remaining chunk choose a fixed representative
from Uⱼ by a rule depending only on j. For instance, take the
first usable table in a fixed order. Let fⱼ be its failure
tuple. Retain the **whole** Sⱼ, including any unusable members.
The following caps are from [the tier definitions](../../src/MomentKeyMass.lean)
12–22, in leaf, branch, suffix and top order.

| Tier test | Leaf | Branch | Suffix | Top |
|---|---:|---:|---:|---:|
| Strong | 614407 | 82 | 2 | 0 |
| Usable | 614407 | 145 | 12 | 5 |

By (2) and the equal leaf caps, all members of Uⱼ have the tier
of fⱼ. Call the chunk weak if fⱼ is usable and fails the strong
test. In a weak chunk an upper cap for strong fails everywhere
in Sⱼ. Give the retained chunk its original weight

    ωⱼ = νᵢ |Sⱼ| / |Ωᵢ|.

It follows that mS+mW ≤ 1 and w ≤ mW ≤ w+b, where w and b
are the original weak and unusable probabilities. Every actual
weak key lies in a retained weak chunk and any surplus comes
from unusable keys. Summing out packet and padding recovers κ,
so Trace (3) proves the tier bound in (1). This uses the general
mixture estimate of Trace (13). A retained unusable row need
not satisfy the row allocation in Trace (4).

**Game and draws.** For each retained j fix a quiet
[Input](../../src/Uniform2754FinalEvent.lean) 60–64. Any [Carry](../../src/Uniform2754DrawExactDraw.lean)
11 can be used at this step, for example the zero function.
For this carry set `oth = pure false`. In the field `other`
the expectation reduces to the indicator of false = true,
which is zero, at most the nonnegative right side. This gives
the entire Input, as in [reference](../../src/Uniform2754FinalClean.lean)
17–21. In a strong chunk the tier test gives h : strong fⱼ.
Apply [postedMasked](../../src/Uniform2754FinalPostedGame.lean)
42–44 to this Input, fⱼ and h. It builds the mask from the
four sets and the four bounds in h, using the zero top cap
to get cardinality zero. This supplies the whole strong
[Spec](../../src/Uniform2754FinalStrong.lean) 19–23. In a weak
chunk use the usability proof for fⱼ in `Wide.data` and the
same Input in [the wide game](../../src/Uniform2754FinalOmit.lean)
48. Both game records inherit `oth = pure false`.
Write Gⱼ for that game and decⱼ for the corresponding
[decoder](../../src/Uniform2754TransportBottomDriverOuterDecoder.lean) 22–37 with this input and fⱼ.
Define, using the very words from §§1–2,

    r(m)   = start(V(m)),
    H(s,m) = decⱼ(Z(s,m)).

By [start](../../src/Alias29ColumnMessage.lean) 70 and [params](../../src/RootEarlyExperiment.lean)
13–17, each start is uniform in ℤ/(2^92), since each residue
has exactly 2^164 lifts. This is the start law of
[config](../../src/Alias29External.lean) 42. Each H entry has
[decodeLaw](../../src/Alias29ColumnDraws.lean) 17–24 by construction. The two decoder
lemmas give the equality of distributions required for the
corresponding game, including the possibility of `none`.
Take d independently by [fair n](../../src/Uniform2754TransportBottomDriverFair.lean) 24–32.

Conditional on i,K,T, the original V,Z are still independent
uniform arrays since K, retention and the decoder were determined
without them. Thus r,H,d have precisely the three product laws
ρⱼ,ηⱼ,τ of Trace §3. Every T in Sⱼ has conditional probability
1/|Sⱼ| given j. Multiplication gives

    μ(j,T,r,H,d) =
       ωⱼ · 1{T ∈ Sⱼ}/|Sⱼ| · ρⱼ(r) · ηⱼ(H) · τ(d).                (3)

Conversely on a supported draw one can recover the same joint
law by choosing the high 164 bits of each V independently and
uniformly, and lifting each H(s,m) uniformly and independently
within its decoder fibre. Indeed each raw array had constant
mass before the coordinatewise restrictions. Empty fibres have
zero output probability. Keep these lifts for the run, including
when a frame has decoded to `none`.

**Score.** On this space use

    X = 1{usable gᵢ(T)} W,

where W uses the full installed trial of §1, even when fⱼ differs
from gᵢ(T). Remaining trial coins may be auxiliary randomness
given the draw. Taking their original conditional law suffices.
Nothing here equates those coins to tape d. A coupling that
does use the tape must preserve both (3) and the trial marginal.
The discarded chunks contribute zero to L. Recombining all
other chunks and averaging out the extra tape and padding
therefore gives 𝔼 X = L, proving (1).

## 5. The remaining label test and replay

At positive weight j let Uⱼ(a) be the subset of Uⱼ with leaf
set a. A single representative can match the true four sets on
all usable members exactly when at most one Uⱼ(a) is nonempty.
Indeed (2) fixes the upper sets, and a single value can agree
with at most one leaf set. Equivalently, for each leaf coordinate
p its selected bit must be constant on the usable members with
the same i,K. To prove this it suffices to express that bit on
usable tables as a function of i,K. It may read several places
of K, and several coordinates may use the same place. Verifying
the bit only on successful runs would leave a different claim.

If the representative can be chosen freely at j, the smallest
unconditional mass of usable label disagreements is

    Δ = Σⱼ ωⱼ (|Uⱼ| − maxₐ |Uⱼ(a)|) / |Sⱼ|.                       (4)

Choose a most frequent usable label in each chunk, with fixed
tie breaking. This attains the formula since T is uniform on
Sⱼ. A random choice independent of T given j gives a convex
combination of the agreement counts and cannot improve it.
For a prescribed label replace the maximum by its actual count.
Extra constraints on the network or decoder may restrict which
labels are available for replay. Formula (4) concerns only
identification of the label. It gives no lower bound on the
probability of an uncovered win.

For example, let E be the event of exact agreement and use the
bits ℓ,I and nonnegative H₊ in Trace §7. A sufficient pair of
estimates for the second line of Trace (12) is

    𝔼 [X · 1{ℓ=I=0} · 1{E}]     ≤ 𝔼 H₊ + b_agree,
    𝔼 [X · 1{ℓ=I=0} · 1{¬E}]    ≤ b_diff.

On the complement of the clean event, ℓ+I covers X. Addition
gives b₁ = b_agree + b_diff. The disagreement mass for the
chosen rule bounds the second left side, possibly very loosely.
One may instead pay just the remaining wins or prove replay
without identifying the whole label. Any errors must still
fit the single budget of Trace (12).

A concrete application must supply a dispatch and carry that
work for the service, prove its observations and charging
conditions, and handle signing, repeated queries, verification
and retries. Choosing a quiet game and an independent fair tape
constructs the sampling law only. In particular (1) neither
proves the local replay nor discharges `LocalMatches` in Trace §1.

## 6. Reproduction

Run the [finite check](scripts/Uniform2754WorkerThreeSampling.py)
from this directory with Python 3.11 or later.

```sh
python3 -IB scripts/Uniform2754WorkerThreeSampling.py
```

First the script checks the disjointness and level implications
of §§2–3 on all 65,536 possible headers. The finite probability
example has two layouts of fibre sizes two and one. The local
word has eight values and a padding bit completes the table.
A two-bit mask splits the tables into chunks of four. In every
retained chunk three tables are usable with leaf labels 0,0,1.
The fourth remains in the sample with zero payoff. Other chunks
are entirely unusable. The decoder has unequal fibres and the
trial reads one of two frame words twice.

The script first sums the raw law including overwritten words
and the coin. It then builds (3) from chunk sizes, lifts starts
and decoded words, and compares both the mass and the
score-weighted mass at **each of 768 atoms**. Retained mass is
1/3, weak mass changes from 1/8 to 1/6, minimum disagreement
mass is 1/12 and both computations give L = 23/384. Conditioning
on usability would give probability zero to the fourth member
in place of 1/4 within its chunk. On the first upper value and
first local table, the first decoded word is empty with probability
1/4 at either start. Filtering for wins changes these probabilities
to 1/2 and 1/4 respectively. These are toy values testing
the disintegration, with no numerical claim about the service.
