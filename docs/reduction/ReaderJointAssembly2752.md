# One population for the measure and physical lookup

This is the assembly for section 4. It uses the Pool transport
of ReaderPoolLaw2752 and TransportedMember2752. The local legal
visit, grant, upper projection and fee statements retain the
hypotheses in the child rows. I use the actual logged submission,
with the sub_eq of SignLogImage2752 on current main.

## 1. Choose the source before the posterior decoder

Fix D, hb and the three upper record families once. Take C to
have the focused owner decision of ReaderNormalizedStart2752
§2 at the target in the upper record or its designated default.
Set F = LogRows.failure hb C. Its defining expression in
ReaderMeasureMask2752 is the required productFail. In particular
at_key holds for the source key even if a later physical key
is different. The upper and owner probability inputs must be
for these same rows. There is no replacement of the owner bit
by the cache distinctness test.

Use Z the positive support of the forward preparation in
ReaderPoolLaw2752 §10 up to and including the salt highs,
before SF, ST and starts. Keep the raw and private ticket
indices, the original secret and entire original normalized
table y, all dummy draws and conditional decorations through
this point. On this finite subtype define L : Leaves by the
rational mass of the point and the key (raw value,source secret,y).
Use the law of raw tickets, a uniform secret and independent
uniform y, in this order. A deterministic record can equally
be added by its graph. Every conditional draw following those
three choices has total one, including a unit/default choice
at any failed guard.

For precision, the only mass calculation in adding one such
decoration is the following, with classical decidability.

```lean
theorem refine_mass {A B K : Type} [Fintype A] [Fintype B]
    (w : A → ℚ) (p : A → B → ℚ) (key : A → K)
    (total : ∀ a, ∑ b, p a b = 1) (k : K) [DecidableEq K] :
    (∑ a, ∑ b, if key a = k then w a * p a b else 0) =
      ∑ a, if key a = k then w a else 0
```

Use sum_congr and split on key a = k. In the positive case
pull out w a and use total. In the negative case every summand
is zero. For varying B use Fintype.sum_sigma and the same inner
argument. Deleting zero terms preserves every fibre. Apply in
reverse order, then sum over the raw tickets for each value.
This gives TagLaw.atom D at each key and hence Represents by
sampler_point of ReaderMeasureRep2752. Let u k be usable (F k).
Choose sel l to be SF on the input of the exposed scan of l at
F (L.key l.val), using the positive-support realization of that
finite draw. Set T = L.tags u sel. Its underlying Leaves is L.
Consequently rep is the preceding calculation, hu and full are
Leaves.hu and Leaves.full. The selector part has not changed the
key marginal. Each live z gives a LiveLeaf since its own positive
summand witnesses positive mass.

## 2. One decoded point

At b = (l,i) use ReaderPricedReplay2752 §2 for the logged
slot. Carry, tape of private coins, public pair, quote, grant
rule, ticket reader and ordinary padding are functions of l.
Only the selector uses i. Frame replies in the panel are
formed from that selector and an option argument. Do not read
the eventual frame from the as yet unsampled observation.
The desk projection of ReaderPanelAudit2752 gives the same
service. The scan is constant over i at l, so optionsAt uses
the decoder that defined sel. All statements use some b and
hold for any idle index.

Finish the forward draw X by sampling starts and ST on usable
points, and forming the frame as in ReaderSourceRows2752 §2.
On unusable points take the dummy draw of ReaderPoolLaw §10.
Equality of the conditional background marginal before the
live test is exactly its equation (1). Keep the independent
original words even at frame locations. F reads the normalized
row data, so the frame draws need not change that source key.
Use the positive kernel decoder and matching permutation π of
ReaderPoolLaw §§3–4. For an old external ticket e, at π e
read the background h, raw and private tickets and interval
coordinate. Decode **one** x. All these projections of x agree
by support. Its eligibility is the original eligibility at e.
In particular the tab argument of TransportedMember is the
matched h at π e. The actual key halves are extra column
indices. They are not tests selecting among the possible x.

On the live subtype set tag = some (l,i) from x and obs equal
to its starts, options and the concatenated prefix and suffix
tapes. On the dead subtype use none, arbitrary obs and zero
charges. The live label is known by the matching equation and
the positive term argument of §1. This construction has no
requirement that π e itself satisfy the old eligibility test.
It does not identify a padded Factory leaf with this tag.

## 3. What can be summed out

Take the external carrier, enlarged by the independent prefix,
free-table and spare factors and suffix, as in ReaderPoolLaw
§7 and ReaderSourceRows §3. All cardinality denominators are
positive. The choice of auxiliary multiplicity is made after
tabulating the finite free sets on every potential member and
column, before adjoining the independent factors. This order
does not use a realized suffix to construct its own free set.

For any rational test on x, its mean on transported tickets
is its forward mean. Expand the test in singleton indicators
and apply the decoder multiplicity of §3 there. For a test
also involving independent factors or a column, first fix
those indices and then sum the same identity. In particular
the following four applications use the identical inverse
link and the same population.

1. For the dead indicator obtain lostMass F T by summing all
   final kernels to one and using the definition of L. Neither
   key column participates in this indicator. For the live
   tag and observation indicator use observation_count in
   ReaderSourceRows §3. The only denominator from concatenating
   the tapes is card (Tape (Q−2)). The whole count is taken
   before conditioning on eligibility. Thus source_counts.count
   follows without dividing by the live fraction.
2. At a fixed matched member and suffix each column has the
   same number of unused table and spare choices. Sum over
   members in an exterior class for CM. For FF at one column
   use the swap on D intersected with its free set of §7.
   At each fine index the chosen free vector and suffix have
   a unique inverse. Sum only over a class fixing the free set
   and its schedule as a function on all suffixes. This gives
   the denominator (2^256)^(card free + Q−6) with the natural
   suffix length Q−6. Equivalently use exponent card free + n
   for n = Q−6. Physical replies outside D are included through
   the spare factor. For Room use the unconditioned count at
   the fixed column and the coarse overlay involution of §§12–13.
   Restrict the source of the injection to the live subtype
   as in PoolTransport. The old carrier is not resampled after
   observing the tag.
3. For source_counts.active take the logged service of §2.
   Use its Calm proof and ReaderPricedReplay §§3–5 on reached
   histories with ReaderMaskPlan's accepted and kept predicates.
   The routed lookup is the function of ReaderLookupSupport
   §§10–11 at this member. Its selected ticket is supplied by
   the actual issue, with the failure implication of
   ReaderNormalizedStart §5. TransportedMember provides the
   same tab for memberScan, zeros, grantInput and rootCells.
   The expanded trial only needs the stated per-query matches.
   SuffixSource gives the pointwise bill inequality and the
   idle case is zero. Thus source_counts applies with the same
   service as the slots defining optionsAt.
4. For a live hit or a charge use suffix_eq in ReaderSuffixCharges
   §1. The observation at the pre-answer index depends on
   the gate projections unchanged by fullGate. Sum out the
   unused factors there. Keep the tested suffix when applying
   the local live estimates and only then average over suffixes.
   For the middle estimate use ProbeMass2752 at each adjacent
   comparison after the common visible projection. Its target
   column inequality sums to the already counted middle charge.
   For the other estimates use the respective deep, quarter
   and upper groupings of ReaderSuffixCharges with the same
   decoded x. These are different reindexings of the same
   finite sums. They need no joint coupling of all local edits.

In particular an observation test can distinguish two tickets
that a coarse refill class identifies. One must start each of
the four calculations from the same full mean. Applying the
overlay involution inside the fibre of a particular observed
tag would require invariance the construction does not claim.
The assembly adds zero incremental μG to the child bills.

## 4. Audit of ReadoutBefore2752

Pass on bramcohen/astra-w23-census b629c488f, against PoolReadout
at bramcohen/astra-w22-nonce 8410d0eee. The two components of
Draw.free are pointwise and unrestricted, including on the complement
of the plan domain. At fixed i,j take its witness ρ. In Lean the
arguments for physicalOfPool are the equivalence
ρ.symm.trans (u.pool i j) and two equations. For each w take
h (ρ.symm w) and simplify only Equiv.apply_symm_apply in that pair
of equalities. Transitivity of its first component with u.last
(ρ.symm w) i j works by unfolding source and Equiv.trans_apply.
Transitivity of the second with u.coins (ρ.symm w) i j works by
Equiv.trans_apply. This type of readout includes the same fallback
on both sides of the free exchange. A conditional coins equation
restricted to retained points would leave physicalOfPool.privateCoin
unproved.

The choice of ρ can depend on i,j. Draw.transfer quantifies over
i,j and then over the reward, and its second premise has the same
column quantification. For the first premise eliminate the Nonempty
in the equality goal and apply Draw.physical. For the second premise
use Draw.free directly. Thus neither a joint permutation across all
columns nor a change of variables inside the tagged posterior is
required. This check assumes the readout, freeData, inhabited finite
replicas and the separate domain, completeness and footprint facts
of Draw.transfer. It supplies no new bound on their construction.
