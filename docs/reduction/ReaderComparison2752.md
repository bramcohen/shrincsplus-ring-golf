# One amount for every row of Reader2752

Conditional paper proof at `3296d667d4`. This supplies the averaging
argument for [Reader2752.cmp](../../src/Uniform2752SecurityImages2752.lean)
given the physical objects in [MachineReader §§3–4](Uniform2754WorkerThreeMachineReader.md).
It also specifies the source expectation to use for the top inequality.

Fix the domain, rows, player and budget. Write P = point2752, q = Q−2,
M = 2^40, K = RawTable × Experiment.Seed Dm, λ = avgKeys nu
(Experiment.original Dm), and use the record interface
of `bramcohen/b1-usable-rec`, `STMT_usable_rec.md`. In particular take
a type J, keyRec : SecretKey → J, rows Ut, Us, Ub, Uo on J of the
four respective layout types, and recMap : RecordMap Dm J Brec keyRec.
Put

    W = W2752rec keyRec Ut Us Ub Uo,
    F = productFail (L2752 Dm) W.

At the pinned revision expand W as W2752 applied to the four functions
`fun _ sk => Ui (keyRec sk)`. Use the same functions for the first-pass
facts and RowsPremise. The target is

    Comparison P F coin v adv (fun _ _ => 0) Q amount (fun _ => 0).

Use Msg = ShrincsGolf.Message. A live key k means λ(k) > 0 and usable (F k).
The fields of [Comparison](../../src/Uniform2752FinalPAveraged.lean)
quantify over *all* keys, including those outside the support of λ.

## Record scope and a choice of source coordinates

Equal recMap records give equal keyRec and agreement on readCells.
Consequently productFail_rec_congr gives equal F and hence equal strong
and usable tests. Changing only ρ preserves F by productFail_rec_rho.
Neither assertion changes the quantifier over k in Comparison. The
coin, v, adv and amount can all depend on the entire k.

Here is a way to specialize the source construction to rows with no
ρ parameter. In [Upper law §2](Uniform2754WorkerThreeUpperLaw.md#2-draw-the-chains-before-locating-their-replies)
the position of a true chain reply depends on the installed coefficients.
Reading it at that position in an ordinary physical argument would
require recovering the position first. Instead normalize the source
chain coordinates as follows, retaining physical positions on the
destination. Include the full classes in Dm. For each valid step at a
fixed layer, tree, leaf and column, fix one distinguished query c in
the class independently of ρ and sk, for instance the least in a fixed
ordering. Each class is nonempty since it contains a true packet.
These [packet classes](../../src/Uniform2752PacketClassifier.lean)
are disjoint and contained in [G2752](../../src/Uniform2752MaskClasses.lean).

Put the prescribed full answer Z_(s+1) at c and store the independent
remaining words in order on the complement of c. At physical placement,
move that answer to the true packet and map the ordered complement onto
the complement of the true packet in order. At fixed ρ and sk, earlier
columns and earlier steps determine the true packet before this class
is placed. The inverse consequently recovers the same packet and
undoes the class permutation, inductively. This is a bijection on the
whole chain array. It preserves its uniform law and recovers all
prescribed replies, including at repeated answer values. Moving only
unprescribed physical words leaves the distinguished coordinates intact.

For the four row predicates use a singleton J and constant keyRec.
On **every** ordinary argument y read the required final full answers
at the distinguished coordinates, project to endpoint triples, and
run the HT3 and successive upper record extractions of
[Upper law §5.1](Uniform2754WorkerThreeUpperLaw.md#51-one-exposed-sigma-algebra).
This replaces only the endpoint recovery step. Tree inputs there use
the triples, fixed controls and predecessor carries. Keep the common
zero sets over all witnesses and the normalized owner test. Disabled
cases retain their defaults. Agreement on G2752 now gives identical
endpoints without installing coefficients. Agreement also on the higher
blocks gives identical predecessor atoms and carries by induction. Thus
the higher-set argument still applies. On the prepared source these
extractions return the actual endpoint triples by construction. The
physical placement still uses the actual coefficients and secret.

For the fine recMap one may take the pair of keyRec and restriction of
y to readCells, so both projections are immediate. Keep the coarser
record of [RowsPremise](../../src/Uniform2752SecurityImages2752.lean)
separate. In particular [RowLayout.own](../../src/Uniform2752FailureMask.lean)
places every judge block coordinate in the read set. Two extensions of
a success record differing at an unused judge coordinate therefore
have different fine records. The exposed record need only determine
the decisions by the success-cylinder, singleton and owner tests.
Use their extraction on the normalized source for rec_keep. Any
argument conditioning on the exposed record must still prove its own
hidden-input law. Equality of fine records is unnecessary for this
step or for preservation of F during a free exchange.

## 1. Data before selecting a price

For each live k let Bₖ be the finite support of its conditional auxiliary
draw, with rational probability law μₖ. Include in this draw the selector
of representatives for the decoder fibres. It can be sampled after the
other preparations by multiplying the two conditional weights. For every
b in Bₖ require the following data fixed before drawing the fair tape,
starts or options, independently of the lifetime and row.

* A [scan input](../../src/Uniform2754FinalPEvent.lean) v with the physical
  carry and oth = pure false. Its other inequality has left side zero.
* An ExtPolicy E, a raw Boolean tree p with p.Safe L for each permitted
  L, and a family V indexed by Tape q with [Timed V 0](../../src/Uniform2754TransportBottomDriverLiveTimed.lean).
  In particular for **every** history of length i < q, agreement at tape
  index i suffices for equality of grant, payload, fiber and other at
  that history. This includes histories outside the service support.
  The policy and tree may vary with k,b.

At this pair use the following definitions, suppressing k,b.

    g = (Strong2754P.postedMasked P v (F k) h).game   if h proves strong (F k)
      = Wide.Scan2754P.game P (Wide.data u) v        otherwise, u proves usable (F k)
    dd = decodeLaw (decoderP P v (F k))
    A d = ((V d).project E.x p [] (fun _ => false)).player
    R d = rewardExt E p d (V d)
    T L d = Stopped.Reader.tables g dd (A d) q L (R d)
    J L w d = Strong2754P.quote q g (A d) L w.

Both games are quiet by the choice of oth. The required equality of
distributions of accDist (config g) and dd follows from
[normal_decoderP or rare_decoderP](../../src/Uniform2752FinalPOuterDecoderP.lean),
using the negative strong test in the second case.

## 2. A local inequality

For every [permitted](../../src/Alias29ColumnStopped.lean) L and row w,

    avg (fair q) (T M) ≤ ofReal (((fair q).ev (J L w)) : ℝ).          (1)

Here avg is the [nonnegative extended real average](../../src/Uniform2754TransportBottomDriverVisible.lean)
and ofReal is ENNReal.ofReal. First, T M d = T L d for each d. The
case L = M is reflexive. In the remaining case L = q ≤ M. Unfold tables
and fix starts r and options H in its two expectations. Apply
[Scene.both](../../src/Uniform2754TransportBottomDriverOuterPack.lean)
to q steps from emptyCore with i = M and j = q, using q ≤ M and q ≤ q.
Taking the first projection preserves the full terminal core. The same
reward reads this core on both sides. This proves the equality under
both tabulations. In particular the proof for q > M only uses reflexivity.

Apply [posted_pay_ext](../../src/Uniform2752FinalPExtMeterBound.lean)
with E, p, g, L, V, w, safety at L, quietness, timing, dd and the
decoder identity. Its conclusion bounds the new left side by

    avg (fair q) (Stopped.Reader.posted g A q L w).

This step averages over d. No inequality for a single tape is needed.
Unfold [Reader.posted](../../src/Uniform2754TransportBottomDriverLists.lean)
and [quote](../../src/Uniform2752FinalPSchedule.lean). Both use the same
sample law and Stopped.charge, so the integrand is ofReal (J L w d : ℝ).
The row remains fixed throughout.

For every d, J L w d ≥ 0. As in [nonnegative_quote](../../src/Uniform2752FinalPExtMeterQuote.lean),
expand Law.ev and use sum_nonneg and mul_nonneg with the sample law's
pos field. At sample output z put h = rates g (z.1 ++ z.2.1).
The charge is nonnegative by add_nonneg applied to
`(bounds h.1 h.2.1 _).1` and `leaveNN _ _ _ _ _ _`.
Thus [avg_nonneg](../../src/Uniform2754TransportBottomDriverTapePrice.lean)
gives (1). The rational fair mean is itself nonnegative by the same
finite sum argument with the fair weights.

## 3. Common type and global fields

Use the finite type B = Option (Σ k : {k // live k}, Bₖ) and
C = B × Tape q. At live k push μₖ along b ↦ some ⟨k,b⟩ to get ξₖ.
Concretely the weight at a tag is the sum of the μₖ weights mapping
to it. Summing first over tags gives total mass one. At other keys use
unit mass at none. Set coin k = [paired ξₖ q](../../src/Uniform2754TransportBottomDriverScenario.lean).
At the matching tags set v k (tag,d) = v and adv k (tag,d) = A d.
Elsewhere use any fixed quiet input and the stopped player. One can
borrow a carry from a live pair given the usable mass estimate
Pr[¬usable] ≤ 2^−160 and the normalization of the auxiliary laws.

Set n and gap identically zero. Define amount k by the following cases.

* On live keys take avg μₖ (fun b => avg (fair q) (T M)), with T from k,b.
* On usable keys outside the key support take zero.
* On unusable keys take one.

More explicitly the results at this W are the following, with μ = coin
and c(x) = ENNReal.ofReal (x : ℝ) on rationals.

    main  ∀ L, permitted q L → ∀ w k (h : strong (F k)),
          amount k ≤ c (mainCost P F μ v adv Q k h L w) + 0
    rare  ∀ w k, ¬strong (F k) → ∀ h : usable (F k),
          amount k ≤ c (rareCost P F μ v adv (fun _ _ => 0) Q k h w) + 0
    other ∀ k, ¬usable (F k) → amount k ≤ 1.

For a live key apply avg_mono under μₖ to (1), then avg_nonneg to
the rational fair means. This yields

    amount k ≤ ofReal ((μₖ.ev (fun b => (fair q).ev (J L w))) : ℝ).

To identify the rational expression, expand the corresponding cost over
coin k by paired_ev. For any tag function s, ξₖ.ev s equals
μₖ.ev (fun b => s (some ⟨k,b⟩)) by interchanging the finite sums in
the pushforward weights. This removes all unmatched tags before using
(1) in the cost comparison. They need no safety or timing proofs.

For main, [strong_usable](../../src/Uniform2754StatusComparison.lean)
gives usability and the masked branch gives exactly mainCost for the
specified L,w. For rare use L = M, permitted by the first disjunct.
The wide branch gives rareCost since 1 − tries^0 = 0 even at tries = 0.
Proof irrelevance identifies the witnesses used to form the games.
For a usable key outside the support both bounds follow from zero being
least. The other field is 1 ≤ 1. This completes Comparison.

## 4. Matching the top expectation

For the source law with key marginal λ require, at each live k, the
auxiliary law μₖ and then the joint product of fair q, the start
tabulation and the dd tabulation. Under these hypotheses unfolding
tables gives exactly the conditional expectation of readout at M.
If terminal replay identifies the fee with 4 f plus the suffix fee S
and the signal-or-hit indicator with η, the result is

    expectedValue keys amount = ε + 4 f (1−ε) + E[S + η],

where ε is the unusable mass and S,η vanish off live keys. Indeed
readout tests the signal at the terminal core, tests the reward hit
and fee with otherBad cleared, and adds the fee even on a signal.
Summing the live conditional expectations and the unit charges on
unusable keys gives the identity. The zero-mass cases contribute zero.

The physical proof still needs the actual auxiliary law, safe tree,
timed family, policy fields, joint source law and replay identity.
Comparison alone supplies no destination coupling or win bound.
