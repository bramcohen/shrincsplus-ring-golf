# Reader charges on reference rows

Use the opens and namespace of [ReaderLiveFees2752](../../src/ReaderLiveFees2752.lean).
Take the population of [RowGate](RowGate2752.md) and the binders of
[gridBounds_of_place_pop](../../src/ReaderPopulation2752.lean).
Use n = Q − 6. This specializes the live-count construction of
ReaderLiveCounts2752 §1 at `db06cde4d`. The point of the specialization
is to keep one middle count in both the marker allowance and eM.

## Hit counts

```lean
def hitsOn (n : ℕ) (P : ℕ → Prop) : ℚ :=
  ∑ i ∈ range n, ind (P i)

theorem hitsOn_spec (n : ℕ) (P : ℕ → Prop) :
    0 ≤ hitsOn n P ∧ ind (∃ i < n, P i) ≤ hitsOn n P

def onUsable {Ω : Type} (Us : Ω → Prop)
    (g : {r // Us r} → ℚ) (r : Ω) : ℚ :=
  if h : Us r then g ⟨r,h⟩ else 0

theorem onUsable_spec {Ω : Type} (Us : Ω → Prop)
    (g : {r // Us r} → ℚ) (hg : ∀ r, 0 ≤ g r) :
    (∀ r, 0 ≤ onUsable Us g r) ∧
    ∀ r : {r // Us r}, onUsable Us g r.val = g r
```

Apply sum_nonneg with ind_nonneg. If the existential holds take its
witness i, use mem_range and single_le_sum with the same nonnegativity
proof, then rewrite both true indicators to 1. Otherwise the left side
is zero. For onUsable split on usability. At a subtype argument use
dif_pos with its property and subtype eta. No nonempty usable subtype
is required.

At fixed a,s take g on a usable row to be hitsOn n of the exact
predicate after the existential in hD0, hM or hA. In particular use
both Q and zavail in the first, M and hid in the second and U in the
third, all from the same atCell. Extend by onUsable to get D0,M,A.
The two lemmas give hD0,hM,hA,d0,m0,a0. Replacing M by the existential
indicator alone would require rechecking the upper bound on markers.
For Jx use onUsable of the rational cast of J of the stated suffix
states. This uses only the underlying row since delta, labels, raw tree
and tape do. It gives hJ by equality and j0 by cast nonnegativity.

## Pointwise budget with inactive fees

```lean
theorem budget_of_paid (n : ℕ) (kind : ℕ → Option LiveKind)
    (paid : ℕ → ℚ) (fee : ℚ)
    (active : ∀ i < n, ∀ k, kind i = some k →
      (actionTable2752 k.row).fee ≤ paid i)
    (idle : ∀ i < n, kind i = none → 0 ≤ paid i)
    (total : (∑ i ∈ range n, paid i) ≤ fee) :
    Short2755.Windows.floorQ * liveJ kind n + liveH0 kind n +
      readerGamma' * liveZ kind n + liveHu kind n +
      Short2755.Windows.floorQ * liveStar kind n ≤ fee
```

Expand the five live terms via kindCount and distribute multiplication
and finite sums as in budget_of_kinds. By stepCharge_split the left side
is the sum of stepCharge (kind i). Compare term by term using idle on
none and charge_le_row followed by active on some. Compose with total.
This avoids charging a default row for an inactive index.

Use onUsable of liveH0, liveZ, liveHu and liveStar for H0,Z,Hu and
star with the same chosen kind sequence per cell. z0 follows from
ind_nonneg. On usable rows additionally require liveJ = Jx for every
column. Rewrite by this equality before applying budget_of_paid.
On unusable rows the budget reduces to fee nonnegativity. The choices
of live kind, seed agreement, paid rows and the three aggregate hit
bounds remain obligations in §4.4 of the [census](StepCensus2752.md).

## Auxiliary allowance

For Kc use ReaderAllowance.count Us star M of Uniform2752NonceAllowance
at `bramcohen/astra-w22-nonce` `0254befc1`. Its row theorem gives
hKb by equality. At an unusable row star and M vanish but Kc equals
26 × 2^40 since 3,115,008 = 26 × 119,808. Summing this term over
both halves yields exactly the correction in hKb. This is an auxiliary
rational bound distinct from the physical count.

Given the aggregate launch and marker inequalities hi,hk for a common
scalar k, apply ReaderAllowance.inputs in Uniform2752NonceReaderInputs
with mass = discarded. Its first projection is hI_pop and the second
is hKb. Indeed total identifies 119808 times the full sum of Kc with
the allowance, so hk implies k ≤ that sum of Kc. The multiplier in hi
is nonnegative. This reduction still requires hi,hk on the same rows,
and the linked failure inequality remains independent.
