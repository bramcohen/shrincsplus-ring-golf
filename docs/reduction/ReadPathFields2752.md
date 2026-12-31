# Numeric path fields of a retained visit

This addresses 4.5.4.2.6–8 in the [census](StepCensus2752.md).
Use the namespace and opens of ReaderInstalledPieces2752 at
`bramcohen/astra-w21-measure` `a7220268a`, inside Routed. The
observation rule is [DeepRead §5.1](Uniform2754WorkerThreeDeepRead.md#51-a-rule-on-every-history).
The goal is the numeric projection in ReaderLookupSupport2752 §2 at
`fac7cb1e4`. There is a distinction between reading a field on a
particular execution and proving an exposed catalog entry has that value.

## Exact comparison for ordinary siblings

```lean
variable {x : Paid} {d w z s i : MachineState}

theorem numeric_siblings_iff (r : Retained x d w z s i) (v : Values) :
    (∀ j, v.siblings.val j = HT3.value (sibling r j).1 (sibling r j).2) ↔
    ∀ j u, r.pr.earlier.Source x.rowIndex (observed (profile x.p) x.rowIndex s) j u →
      v.siblings.val j = HT3.value u.1 u.2

theorem numeric_siblings_retained (r : Retained x d w z s i) (v : Values) :
    (∀ j, v.siblings.val j = HT3.value (sibling r j).1 (sibling r j).2) ↔
    ∀ j, v.siblings.val j = r.o.val j
```

For the forward direction of the first equivalence use
OwnerCodec.Earlier.source_eq on the given Source. Its equality says
exactly sibling r j = u by the definition in ReaderInstalledRoute2752.
Rewrite the two projections simultaneously. In the reverse direction
instantiate at sibling r j using r.pr.earlier.source_at. Both source
lemmas are in [SignOwnerPathInputs](../../src/SignOwnerPathInputs.lean).
For the second equivalence use r.source at this same witness.
This needs neither equality of two arbitrary trace lists nor an inverse
of the numeric decoding. In particular an observation providing just
the numeric value can bypass the pair equality of Matches.path.

To discharge the right side of the first equivalence, split Source
using [SignOwnerWalk](../../src/SignOwnerWalk.lean). Write k for
profile x.p. At traversal index n the slot is 35−n. Use the following
disjoint ranges, with q the index from the beginning of that range.

| Range | Length | Actual source to match |
|---|---:|---|
| HT3 | 7−k.val/2 | topNode x.p r.pr.earlier.topIn q |
| HT2 | 8 | lowerNode at ht2 with the corresponding pairs and lowerIn |
| HT1 | 9−k.val%2 | lowerNode at ht1 with the corresponding pairs and lowerIn |
| HT0 | 8 | lowerNode at ht0 with the corresponding pairs and lowerIn |
| Owner | 4+k.val%2+k.val/2 | ownerNode k x.rowIndex (observed k x.rowIndex s) i q |

The lengths sum to 36. For k equal to 0, 1, 2, 3 the owner starts
at 32, 31, 31, 30 respectively. The non-owner sibling depth at q is
the range length minus q. Owner depth is OwnerPath.top (owner k)
minus q, ending at zero. These formulas follow by reducing
[SignPathStrip](../../src/SignPathStrip.lean) at a valid local q.
The owner case uses the **state i** from the type of r.pr.earlier.
Its pairs are observed at **s**. Substituting s for both states would
need a separate preservation lemma. The first, second and third
disjuncts of Source now give the top, lower and owner equalities at
their respective slots. This reduces the comparison to the five
displayed reads, including the actual selected owner ancestry.

## Four nonces and four quotients

```lean
theorem numeric_tips_iff (r : Retained x d w z s i) (v : Values) :
    ((∀ j, v.nonce j = r.reads.nonce j) ∧
      (∀ j, v.leaf j = r.reads.leaf j)) ↔
    ((∀ j, v.nonce j = (nonces r.pr j).toNat) ∧
      (∀ j, v.leaf j = labels r.pr j / newCT j.val))
```

This is definitional by Retained.reads in ReaderFieldsRetained2752,
as used in Matches.project. For j = 0, 1, 2 choose layer ht0,
ht1, ht2 respectively. Take its pair list from r.pr.pairs and its
initial state from r.pr.first. The nonce is bits 0 through 31 of
the word at the chosen depth-zero pointer plus 16, zero extended
to 64 bits and converted to Nat. The label is HT3.value of the two
words at the **opposite** depth-zero pointer and that pointer plus
8. For j = 3 use d with the selected HT3 leaf and its opposite at
depth zero. These are exactly the four reductions of nonces and
labels in [SignHeadValues](../../src/SignHeadValues.lean), using
[SignLowerPath](../../src/SignLowerPath.lean) and
[SignHT3Carry](../../src/SignHT3Carry.lean).

Divide the decoded opposite value by 54,398, 55,563, 55,713 or
55,304 in that order, by [newCT](../../src/Uniform2752ScreenCensus.lean).
The HeadTrail readNonce and readCarry lemmas identify the associated
stored words when a trail is supplied. They do not require retaining
the remainder for the quotient comparison. The separate quarter
nonce at offset 48 and the opposite top quotient are outside these
eight fields.

## What remains physical

The exposed path must give the chosen nonce and opposite depth-zero
value or its quotient at each layer. Ordinary siblings alone do not
determine these fields. For instance two abstract records agreeing
on all 36 ordinary pairs can assign different low nonce words 0 and 1
at one chosen leaf. This is a counterexample to inference from the
ordinary projection alone, without asserting both records are
reachable executions. For the full observation the remaining premise
is that the selected records correspond to these same paths and
states. The three equivalences do not construct this correspondence.
