# Product metadata from group bounds and offer eligibility

Trade PM, 0 μG, allow 14000 B for these lemmas, 0 CPU s
credited. Medium proof risk. Replace the seven representative
ranges of CostTasks P1. Keep the same full checkContractMeta
conclusion. The same arithmetic certifies the three parts
of checkTermFastOk before packing. This does not remove
validation of sparse addresses or equality to a packed entry.

## Edge invariant

Use the CellCommon namespace and opens at 3390f1aff.

```lean
def GoodGroups (E : EdgeBank) : Prop :=
  ∀ sh ∈ ([0,1,2,4,5] : List ℕ), ∀ role < 3, ∀ k < 9, ∀ m < 5,
    ∀ e ∈ E.get (groupIdx sh role k m),
      e.a + e.b ≤ k + m ∧ ∀ p ∈ e.shifts, p.1 ≤ 13

theorem active_next (q j k x y m role older : ℕ) (e : CompactEdge)
    (hq : 9 ≤ q) (hj : j ≤ 10)
    (hc : activeContractCoreB q 9 j k x y m role older = true)
    (hab : e.a + e.b ≤ k + m) :
    supportedB q (j+1) (nextStateKXY k x y m older e) = true

theorem group_meta (q u j : ℕ) (S : NatBank) (E : EdgeBank)
    (hq : 9 ≤ q) (hj : j ≤ 10) (hg : GoodGroups E) :
    checkRange 0 6006 (checkContractMeta q u 9 j S E) = true
```

In active_next simplify the minima to 8 and 9. The first
successor coordinate is at most k+m ≤ 8. Since e.a+e.b ≤ k+m
no subtraction saturates and

    (k+m−e.a−e.b) + (y+e.b) + e.a + x = k+x+y+m.

Adding older gives the previous contract count, at most 9.
For j = 0 the active test forces x = older = 0 as required
by stage 1. For j = 1 it forces older = 0 for stage 2.
Stages 3 and 11 have no further restriction. At j from 3
through 9 the active test requires older to be zero or
9−k−x−y−m. The displayed identity gives exactly the successor
endpoint condition for stages 4 through 10. This proves the
Boolean result by cases and natural arithmetic.

Apply checkRange_of_forall for group_meta. On a rank outside
numStates or an inactive core the test returns true. Otherwise
hc supplies all four index bounds including role < 3, and
shapeOf u j belongs to the displayed five-element list for
every u. Use List.all_eq_true twice. Each edge passes by
active_next and every stored shift satisfies 13 < 20. There
is no assumption that the state bank is the canonical one in
this argument. To use checkContractMeta_at on a concrete active
core, keep the independent checkRankInv proof. Here
3 · numStates 9 = 3 · choose 14 5 = 6006.

The bound on e.a+e.b matters. For example at j = 10, q = 9,
k = m = x = y = role = 0 and older = 9 the core is active.
An edge with a = 1 and b = 0 would produce count 10. Merely
checking shifts would miss this failure.

## Term invariant

```lean
theorem offers_fast (q u j mask : ℕ) (S : NatBank)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (s : Mix.State) (hq : 9 ≤ q) (hj : j ≤ 10)
    (hinv : checkRankInv 9 S = true)
    (hs : supportedB q j s = true)
    (hm : ∀ i ≤ q, ∀ r ∈ quota i, activeShiftB mask 3 r.1 = true) :
    (rawOffers q u rad quota j s).2.all (checkTermFastOk q 9 mask j s) = true
```

Induct through the folds in rawOffers. In the outer fold keep
the index t equal to the number of coefficients already visited
and require every term in the reversed accumulator to pass.
For a nonzero z at t and l ≤ h use the PO notation K = k+x+y,
h = s.h, n = q−K−h, m = t+l. The retained branch has m ≤ 4,
k+m ≤ 8 and K+h+t ≤ 9. Thus rem = h−l ≤ 9−K−m. Each selected
older, whether rem, zero or the upper endpoint, satisfies
K+m+older ≤ 9. Every listed role is below three, and at m = 0
only role zero occurs. The support premise gives k ≤ 8.

For 3 ≤ j ≤ 9, if rem is not already an endpoint, the chord
uses only endpoints. At j = 2 support forces w = 0, hence the
exceptional role one has zero numerator and is skipped. At
j = 1 also h = 0, so l = 0, older = 0 and the only surviving
role is zero. At j = 0 support forces x=y=h=w=0 and k ≥ 1.
Here alphaOf is (0,1), so the selection polynomial equals
1 followed by n zeroes. Induct on polyPow n 1 0 starting at
[1]. Each polyStep appends one zero since the shifted copy
has multiplier zero. Thus only t = 0 emits, m = 0 and
older = role = 0. This proves activeContractCoreB in all cases.

At j = 3 the quota index is capped by q, so hm proves
activeShiftB. Else the only shift is zero. From
activeContractCoreB_bounds and rank_state_inv the rank of
⟨k,x,y,m,older⟩ is below 2002. The base index is below
6006. At stage 3 multiplying by four and adding the shift
gives an index below 24024 < 2^15. Otherwise the base index
is already below 2^13. These are contractDepth 9 j. All
three Boolean conjuncts therefore hold for every emitted term.
The nested folds preserve the invariant when they skip a
candidate, concatenate a list or prepend a term. Reversal
preserves the universal test. No positivity condition is
needed on rad or quota denominators for this implication.

## Census

Run `python3 -I -B docs/reduction/scripts/ReaderMetadata2752.py`.
The digest of the group and quota rows is
`306e9b914f157478f7e7e121490fb49603a4e294e292784cfb8d48b3e67f9528`.
The raw data satisfy the edge bounds, the PB total and flat
relations and all 1700 quota entries across 33 cells pass
their masks. Validate the corresponding actual EdgeBank.get
values, including empty groups. The five shapes times 3·9·5
give 675 groups with 5138 edges and 37904 shift entries.
Fold GoodGroups into the existing PB bank checks.

For comparison the seven P1 ranges have 42042 rank-role
positions. Enumerating the active tuples gives 13565 group
visits, 143042 edge visits and 1029124 shift visits. This
uses canonical enumeration for the count only. The structural
argument needs no enumeration of these states. A candidate
that already uses direct checkStepAt through PB without
separate metadata evaluation may see no incremental time
saving. In that case use the lemmas to discharge support and
term checks directly.
