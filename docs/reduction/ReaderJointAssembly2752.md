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

For row 4.5.3.1, use TransportedMember2752 and PoolTransport2752
as notes on bramcohen/astra-w23-census at fded24cc4. The proposed
sourceWith, agreeWith, attachedWith and expandedWith use a
transported table. For their Lean ingredients use the separate
bramcohen/astra-w21-measure revision 1f8852536.

* SignLogInstalledGridColumn2752 line 88 defines GenuineSource.template.
  Its gate uses installedGate on the very record supplied at u.
* SignLogInstalledGridGenuine2752 line 95 proves Ordinary.installed_seed
  given Gen, the deepAt identification and coordinate zero.
  ReaderInstalledSource2752 lines 78–84 show the application at
  key i j for the original table. For attachedWith apply the same
  lemma to the new record, retaining those three hypotheses.
* SignLogInstalledGridCarrier2752 line 91 defines fullGate.
  ReaderInstalledSource2752 lines 40 and 49 give Attached and
  Attached.full. The transported use still requires the selected
  ordinary table agreement at that same member.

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

## 5. Simultaneous gate data on usable exteriors

This is §9.1.1.2 of StepCensus2752. Use the namespace, variables
and opens of SignLogInstalledGridCarrier2752 around Template.expanded.
The following statement is for the actual expanded carrier used
in NonceJoint2752 (40047e9e7), with any one fixed fallback.
The hypothesis full is the third conclusion of the tags construction
(Leaves.full), applied before the external matching permutation.

```lean
theorem Template.usable_record
    (full : ∀ k, usable (F k) → 0 < T.toLeaves.mass k → T.live k)
    (ω : {w // (P.expanded n back).usable w}) :
    let B := P.expanded n back
    let t := (P.link n).symm ω
    let u := t.1
    let k := T.key u.val.1.1
    0 < T.p u.val.1.1 ∧ usable (F k) ∧ T.live k ∧
    B.layer ω = P.layer u ∧ B.tree ω = P.tree u ∧
    B.labels ω = P.labels u ∧ B.suffix ω = t.2.2.2 ∧
    (∀ i j, (B.gate ω i j).Δ = B.layer ω ∧
      (B.gate ω i j).sk = key i j ∧
      B.gate ω i j = fullGate (P.gate u i j)
        (swapCells t.2.1 (P.decode i j u t.2.2.1).2).2)
```

Set z = u.val.1.1. The bound of u.val.1.2 gives positive
copies T.p z. If T.p z ≤ 0, then T.p_nn gives equality to zero.
Substitution in copies_cast makes the rational cast of the positive
number of copies zero, impossible. This proves positivity even
when T contains leaves of zero weight. Since z belongs to the filter
for k by reflexivity, single_le_sum with T.p_nn bounds T.p z by
T.toLeaves.mass k. The second conjunct is u.property by unfolding
eligible. Apply full with this proof and the positive mass just
shown. The four exterior equations are reflexive by Template.expanded,
and the universal conjunction is ⟨B.hd ω i j, B.hk ω i j, rfl⟩.
The proof can alternatively omit full and the live conclusion
when only the gate comparison is requested.

For the §4 installation take P from sourceWith in TransportedMember2752
with tab u = (π u.val).2.2.1. Then expandedWith gives Attached for
every i,j at this **one** member, fixed seed and tab. The ordinary
record supplies vs, fi, vo, un, pl, ho, hb, rs and us. The table
condition is provided for each completion by fullGate. To use them
simultaneously introduce ω once, reduce t once, then introduce the
arbitrary columns. All eight non-proof inputs of the family builder
are the same projections of the record at u on each side, since
fullGate changes only the completed table and placement proof.
For comparison of the deep data use transitivity of the two hd
equalities. In the Place field rewrite both family arguments to
the common family before introducing a dependent cell, as in
CommonGate2752. This specializes AuditJointPopulation2752 to
the transported record and avoids requiring a Common.Rows
representation of the new population.

Two scope limitations matter. First, usable in MomentKeyMass gives
exactly the four cardinal bounds 614407, 145, 12 and 5 in leaf,
branch, suffix and top order. It does not imply a stronger mask,
a successful signing path, or even positive probability for an
arbitrary key outside a ticket. The record fields follow from the
construction on all Members. Second, π preserves the eligibility
test against the decoded experiment, not necessarily the original
key map evaluated at π u.val. Never build a Member from π u.val
with u.property. Keep u for eligibility and use the single
transported tuple of TransportedMember for the decoded facts.
Neither the suffix nor the spare is selected again per key column.

## 6. Audit of direct eligibility and the decoded key

NonceFreshCarrier2752 at 12c774beb on bramcohen/astra-w22-nonce
passes the finite counting and §5 support check under its stated
hypotheses. This is an alternative for 4.7.5.2. Keep the block
choice in 4.7.5.1. No cost or probability improvement is assumed.
The change concerns the member predicate and its supporting count.
It requires a coordinated change of the member type.

For fresh_product, reindex E by the dependent sum over x of
{e // dec e = x}. The map sends e to its own image and itself.
The inverse forgets the image and the two inverse equations
follow by the fibre equality. At fixed x,a the summand is
constant on this fibre, so the inner sum is the cardinality
times f x a. Substitute mass and distribute over x and a.
This works even with empty fibres and arbitrary signed f.

For the expanded row define leaf r from the decoded experiment,
ignoring the independent prefix attached to r. The useful
intermediate equation in the notation of §5 is

```lean
theorem decoded_live_key {E : Type} [Fintype E]
    (leaf : E → Z)
    (law : ∀ z, (Fintype.card {r // leaf r = z} : ℚ) =
      (Fintype.card E : ℚ) * T.p z)
    (full : ∀ k, usable (F k) → 0 < T.toLeaves.mass k → T.live k)
    (r : E) (hr : usable (F (T.key (leaf r)))) :
    0 < T.p (leaf r) ∧ T.live (T.key (leaf r))
```

Take fresh_product with the indicator of sourceLeaf x = z
and A the prefix type. Reorder Rows as E₀ × A where E₀ is
the decoder domain. Sum the indicator over A and use the
sourceLeaf marginal. This proves law with E = Rows T a D R.
The marginal is the full leaf identity, stronger than matching
only key masses. For the construction of §1 keep the actual
forward leaf in x before adding the decorations, including for
the dummy service. Each decoration sums to one given the leaf
and all previous choices. The fibre indicator now tests the leaf
in place of the key in refine_mass. Iterate that lemma to obtain
T.p z. Repeated keys need no injectivity.

To prove decoded_live_key, the fibre for leaf r contains
⟨r,rfl⟩. Its cardinality is positive. If T.p (leaf r) ≤ 0,
law makes it nonpositive since card E ≥ 0. Use the positive
leaf as one summand of the key mass, all others nonnegative by
T.p_nn. Apply full using hr. The same proof also gives the
positive decoded support required for any record property
proved on supported draws.

### Replacement of the simultaneous statement

Use the §5 context with P generalized to the template predicate
`fun r => usable (F (T.key (leaf r)))`. Change Member and the
live subtype of link accordingly. Set expanded.usable w to the
same predicate at (P.flatten n w).1.1. With leaf and law as above
the exact target after this generalization is

```lean
theorem Template.fresh_usable_record
    (law : ∀ z, (Fintype.card {r : Rows T a D R // leaf r = z} : ℚ) =
      (Fintype.card (Rows T a D R) : ℚ) * T.p z)
    (full : ∀ k, usable (F k) → 0 < T.toLeaves.mass k → T.live k)
    (ω : {w // (P.expanded n back).usable w}) :
    let B := P.expanded n back
    let t := (P.link n).symm ω
    let u := t.1
    let z := leaf u.val
    let k := T.key z
    0 < T.p z ∧ usable (F k) ∧ T.live k ∧
    B.layer ω = P.layer u ∧ B.tree ω = P.tree u ∧
    B.labels ω = P.labels u ∧ B.suffix ω = t.2.2.2 ∧
    (∀ i j, (B.gate ω i j).Δ = B.layer ω ∧
      (B.gate ω i j).sk = key i j ∧
      B.gate ω i j = fullGate (P.gate u i j)
        (swapCells t.2.1 (P.decode i j u t.2.2.1).2).2)
```

Apply
decoded_live_key leaf law full u.val u.property. This gives the
first and third conjuncts. The middle one is u.property itself.
The rest is exactly the definitional expansion in §5. P.decode
still denotes the later spare equivalence, distinct from the
posterior decoder. There is one u for both columns and all
spare choices. Never use u.val.1.1 as z on this route. For
independent fair ticket and background bits t,h take leaf = h,
with usability testing one. The row t = 0, h = 1 is live while
the old key at t fails the test.

### Limits of the count

For hε sum law over all rejected leaves and multiply by the
common sizes of the swap table, spare and suffix. This gives
lostMass F T times the full carrier cardinality. Positivity of
that cardinality and lost_small give a live row by contradiction,
including for the initial menu in ReaderLookupSupport2752.
No equality with old ready or match_rows is used. Keep all
columns in the source test. For an arbitrary column test
depending on the original e beyond dec e, fresh_product alone
does not rewrite that test. Either prove constancy on every
decoder fibre or retain the fibre index in the inner sum
before normalization. For example a constant decoder on two
points does not determine the indicator of the first point.
The hε and sourceLeaf tests above are constant on fibres.

The fillFallback permutation used by poolReadout acts on the
whole local pool and is still required. The subsequent exchange
can also depend on the column. Template.before_eq now splits on
fresh at the first flattened row in both draws. Its positive
case uses swap_read, its negative case uses the identical
fallback. The actual Room inequality and prescription replay
remain open inputs. No claim is made here that the old
Template.carrierTransfer or Assembly.bridge can consume the
new predicate.
