# Finite plans and supported witnesses

Conditional pass at e2bb9a023 on bramcohen/astra-w19-supplier for
ReaderPhysicalCylinder2752 (2.1.2 and descendants) and
ReaderPhysicalSupport2752 (2.1.6, .1, .2 and .4 with descendants).
Also checked the vectorAway step 2.1.6.3.1 in ReaderPhysicalAssembly2752.
The cylinder implication uses the old success predicate. The support
version changes the predicate throughout. Neither check establishes
a machine comparison.

## Observed plan

Checked Plan.run, Plan.covered and Plan.transfer in ReaderPhysicalControl2752
against SignedRow.Certified in ReaderPhysicalControlReplay2752.
The key quantifier is correctness at every physical vector, with no
requirement of coverage except at L. For the forward implication
compose observed.symm, transfer at the given agreement, and correct
at the given key and hash. In particular no realization of the
alternative vector by a successful snapshot is required.

For the converse use the finite type

```lean
Owner p × (Σ t : Fin 6, Rank p t × Fin 8)
```

All factors are finite, including the rank fibre at each site.
Read coordinate (o,⟨t,i,d⟩) by asking o,t,i,d in that order and
indexing the table by o,t,d,i. Flattening followed by unflattening
is the identity by function extensionality. For the full read let
J be the remaining list and v a function into Alphabet. For each
T prove the following by induction on J generalizing v.

    (∀ c ∉ J, v c = flat T c) →
      (full J v).run T = resultAt p T

For a head c update v at c with the answer. At any coordinate
outside the tail use update_self if it is c and update_of_ne plus
the hypothesis otherwise. The empty list case follows by extensionality.
Start at flat (L p) with the full enumeration. This argument also
works for duplicate reads.

Filter the original enumeration by presence at y.choose, where
y is a proof of L.success p. At each match recurse and on a mismatch
invoke the full read starting from its original array. On the observed
branch the equality test is reflexive. Therefore covered reduces to
presence of the head and coverage of the tail. For any T the run is
resultAt p (L p) if all entries in the remaining list match, and
resultAt p T otherwise, by induction using the full read lemma.
At the initial list and physical T invoke the stated cylinder condition
in the match case. At L the result is reflexive, including for an
empty support. This supplies all three conjuncts of Certified.
Activity supplies y by projection of the cache success field and
the realizing reading by y.choose_spec.

## Changing the witness

In the notation of ReaderPhysicalSupport the transport step is

```lean
theorem support_move {p : P} {E G : Paid → Prop}
    {T U : Vectors.LocalLabels p} {a : Reading p}
    (h : OnSupport E T a) (incl : ∀ x, E x → G x)
    (same : ∀ o t i, a.2.2.present o t i → ∀ d,
      T o t d i = U o t d i) : OnSupport G U a
```

Keep x and its Shot from h.1, applying incl to its eligibility.
Compose h.2 o t i mem d with same o t i mem d. This transports
existence. Equality to an independently chosen reading still
requires the comparison on the intersection. Proof irrelevance
identifies proofs of a single existential, never two witnesses of
that existential. For the separate vectorAway step first rewrite
both installed keys to the common base projection. Use the unchanged
place as the first place in its inequality and the exceptional
place as the second. Bank.book containment and agreement on Away
in D are exactly the remaining premises of Uniform2752NonceAwayVector.

In Uniform2752NonceLiveProjection.projectedLabel replace the
congruence on ha.2 by h.2 at mem and d. Use Shot.real for the
readRank inputs. In Uniform2752NonceVisitOperands the child fill
at b has AtRank by each b. The equation for its vector value is
h.2 at Snapshot.presentBranch hlt i mem b and degree seven.
Thus atRankValue gives the degree-zero fill label on either side
of the pair. Parent presence alone would have the wrong index.

For Extracts, lookupAt and the fixed success choice give the first
projection of Block.observe. In the decoded case apply indexDecoded
with the filtered live set, readFill, the chosen hash, degree and
the column of T. Finset.mem_filter supplies precisely mem for
projectedLabel. The embedding is on positions, so repeated labels
do not invalidate it. In the empty case use the zero owner justified
by ownerCount and owner_cases in slotRanks, site and degree zero,
and Fin.elim0 for the embedding, its injectivity and the value proof.
Use this same selector in all consumers. No equivalence of caches
under the old and new success predicates follows.

## Eligibility transfer

Conditional pass for ReaderPhysicalEligible2752 at the same revision,
2.1.6.5, .5.2, .6, .6.2, .7 and .7.1–3, plus the firstHash
transport at 2.4.3.2.1.3 and 2.4.3.5.2.2. Take DirectGate from
3fa634e06 on bramcohen/astra-w22-nonce. In particular require Fixed
on each attached menu and Scheduled on the actual trial. This
checks transfer given these premises, including the raw and secret
equalities and the away hypothesis.

For T the installed hash, K its key and H ordinary, extract the
intermediate equation of actualZeros before projecting site pairs.
Use a.quarter to rewrite G.Q.Z. The proof is seed_congr followed by
the symmetric labels_eq, using readSeed and symmetric readDeep
with coverage from hb. Apply at any location of p, including
every row-two selector used in the initial labels. DirectGate.read
has conclusion T q = H q for Direct q using exactly Fixed,
Attached, Keeps and book containment. At an actual payment
substitute its key, hash and place, then take the given CoeffAt,
Scheduled, the pointwise deep equation and this direct read.
No inactive premise is needed until obtaining such a payment.

For firstHash apply localLabels at D = Bank.book with containment
by reflexivity. LocalReads asks for permitted (.leaf p), whose
first conjunct is precisely the hypothesis of firstHash_off.
For a Direct query use word_zero and reduction modulo 256,
since 256 divides 2^64. Either low byte 0 or 4 contradicts
word zero being 3. Thus firstHash_off composes with the same
DirectGate.read. For Scheduled the list is fixed by r and H.
A classified query belongs to G2752 by UpperWalk.step, excluding
the changed framed message. The coefficient requests are excluded
by the same reasoning using commonCell. This proof uses Keeps at
T only. It gives no general Keeps assertion for firstHash.

For two members write mix R H with R = rawRef r. On the query
list at mix R H, the equality to mix R T is reflexive on none
and the symmetry of Scheduled on some. Use UpperWalk.onList in
that direction. Rewrite the common raw table and use mixEq with
the exceptional place z between the installed hashes. Reverse
the list equality on the second member. For a classified entry
on this shared list the two ordinary replies are equal through
the two installed replies by Scheduled, step, bank and hG.
Therefore the unchanged payment hash meets the transported
Scheduled clause. This does not compare arbitrary off-list
ordinary replies.

At p distinct from z use readsOff with inequality p ≠ z and
localLabels at the common installed key. Compose on both sides
with the actual deep equations. For PublicAt use its Away z
component, the block-zero projection for Bank.included, and the
two DirectGate.read equations. The place field is unchanged
and CoeffAt rewrites by raw equality. All these equalities reverse,
giving the required equivalence for each fixed payment. It would
be too strong to infer that two different payments use that same
key or that they produce the same owner control.
