# Suffix projections and the paid classifier

## 1. Both sums use the same projection

Use SignLogInstalledGridCarrier2752 at 0254befc1. Put B = P.expanded n back.
For a usable ω set t = (P.link n).symm ω, u = t.1, d = t.2.2.2.
For any column i,j use g = P.gate u i j. In particular take this
gate **after** any Pool transport of the entire preparation. At index l
compute

    Run ((schema (P.layer u)).service d) (P.tree u) (P.labels u) l

on the weighted side. Its equality to the run with B.layer ω, B.suffix ω,
B.tree ω and B.labels ω is reflexivity by Template.expanded. This includes
the continuation, history and release map. No induction about execution
on Draw.lastTable is required. For example the exact statement in the
opens of the carrier file with its existing parameters is

```lean
theorem suffix_eq (ω : Live F T a D P.aux n) (l : ℕ) :
    let B := P.expanded n back
    let t := (P.link n).symm ω
    Run ((schema (B.layer ω)).service (B.suffix ω)) (B.tree ω) (B.labels ω) l =
      Run ((schema (P.layer t.1)).service t.2.2.2) (P.tree t.1) (P.labels t.1) l
```

The installed gate updates T and its placement proof. The second update
fullGate changes precisely these two fields again. In HitDQ substitute
g.Q and g.zavail, in HitMid g.M and g.hid, in HitUp g.U. These are
definitionally the projections on the expanded gate. DeepEvent takes
the same layer, labels, tree and tape. Hence each indicator, including
every witness in its existential, and each pre-answer test using those
projections is identical. This argument does not apply to an observer
of T itself.

For any such summand f set its value on dead copies to zero. Split the
sum over the carrier into its two subtypes and discard the zero sum.
Reindex the live subtype by link. Its membership proof is exactly the
eligible proof in u, by flatten and link. Sum out Tables D and P.spare,
giving the common factor card (Tables D) × card P.spare. The remaining
sum is over members and d with the original multiplicities of the row
tickets. Use the same reindexing before grouping into weighted classes
on both sides of §4.4.2. In particular the tape is never replaced by a
fresh tape conditional on seeing an active step. If the live member
uses a transported predicate, count that predicate at the transported
preparation as in ReaderPoolLaw2752. A change of the dead fallback
does not affect this proof.

## 2. Define policy and kind together

Use the R6 policy in ReaderService2752 §4 with the following choice of
its partial fees. Use Seed.seed around its base choice, on the actual
priced snapshots. Take First as the first branch of the kind definition.
On First choose seed. On its complement use the following simultaneous
return of kind and base choice. The base choice on First can be row
zero since the wrapper overrides it.

* On a missing snapshot take none and row 11. On sign, done and frame
  take none and row 0. On query (0,255) take suffix and row 6 before
  testing the cache. On any remaining cache hit take none and row 0.
* On remaining asks use the selectors of ReaderLiveCounts2752 §1 in
  their listed order. For a deep miss in the three respective laws
  return deep/2, guard/8, low/7. For a selected unavailable quarter
  zero return deep/2. For a selected middle operand return middle/1.
  For an unavailable upper input return upperI/9 on an interior and
  upperS/10 on a start. Each pair keeps the full fee. All decisions
  precede comparison to the guessed word. The mark guard changes only
  the mark. On the remaining choices return none and the underlying
  output policy with its allowed inactive fee. This includes the
  balance guards for ordered terminals.

For using the classifier in R6 the selectors must be implemented from
the panel and priced snapshot. Agreement with the physical selectors
and the disjointness needed for hit coverage are separate service and
replay obligations. The following budget holds even if different
selectors are used, provided the same decision supplies kinds and fees.

First on an ask is by definition the conjunction of an empty cache
lookup and Salt, Coef or Bottom. Use the full predicates including
the upper word restrictions and row/degree witness. Seed.unframed
excludes a frame. Modulo 256 the three cases give 2 by reducing the
salt congruence again, 1 directly, and 231 by Seed.bottom_low.
Thus 255 never takes seed. A repeated form fails First and skips
padding, hence takes none. Non-asks fail First and cannot return
seed. This also handles arbitrary malformed asks.

In the opens of ReaderLiveFees2752 with the Seed definitions in scope
the counting lemma is

```lean
theorem count_seed {n : ℕ} (kind : ℕ → Option LiveKind)
    (first : Fin n → Prop)
    (same : ∀ i : Fin n, kind i.val = some .seed ↔ first i) :
    liveJ kind n = ((Finset.univ.filter first).card : ℚ)
```

Use classical decidability. Expand kindCount and replace the range sum
by the sum over Fin n using Fin.sum_univ_eq_sum_range. Rewrite by same,
then sum_filter on the constant one and cast the cardinality. Apply
with first i = First (snaps i). Removing the four initial padding
actions preserves First since they cannot cache a form and translating
an issue changes no ask key. At suffix index l inspect the translated
ask and project earlier asks in order, skipping signs. The cache search
sees exactly the suffix ask keys followed by the four padding keys.
For a form those keys fail equality. For a non-form the cache result
is immaterial. This proves equality to suffix J on the replay of
ReaderService2752 §5. The grid uses the common suffix of §1.

## 3. Pointwise price

Take paid l to be the actual fee at the corresponding suffix action.
On First use Seed.choice_first, whose fee floorQ is row 6 by the
action table. Otherwise Seed.choice_other uses the base choice at the
actual memory and balance. Destruct the simultaneous return in §2.
Every some case gives exactly (actionTable2752 k.row).fee by reduction
of LiveKind.row. None requires only nonnegativity by validity, including
the cases with zeroed fee. Apply budget_of_paid of RowCharges2752 at
279e229b6 with total by equality for the suffix sum, or transitivity
for a larger bill. Substitute count_seed before this comparison.
Off usability use zero counts and a nonnegative bill. This proves
the arithmetic budget without replacing any inactive fee by the full
row price. The four initial actions pay separately. This proof supplies
no comparison of the bill with the source expectation.
