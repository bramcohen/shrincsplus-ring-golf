# An endpoint coefficient bound for pooled Late pages

This is a one-sided kernel-cost option inside RP-2. It uses a
common normalized pool page across loads. Fine transitions can
still be evaluated at their actual load. The option needs an
invoice fit and a complete positive-support proof. It preserves
the proof's tariff and public endpoint if those checks pass.

## The load factor cancels before the dot product

Fix width, stage `b` and origin count `k`. In
`LateDirectEval.triangle`, let `D = den u b`,
`W = 16 * radix b`, and `d = e+l`. A coefficient of
the raw triangle has an outer `D^(n-d)` and the
`Packed.bump` factor `W^(n-k-d)`. On its support
`k+d≤n`. The stage divides by
`Packed.scale u b n 1 = D^n * 4*W^(n+1)`.
Since `D,W>0`, the two factors cancel exactly to

```
(D^(n-d) * W^(n-k-d)) / (D^n * (4*W^(n+1)))
  = 1 / (D^d * (4*W^(k+d+1))).
```

Thus the normalized transition coefficient's load dependence
comes only from the packed polynomial coefficient, support
and lookup. The `rate u b k e l` factor itself uses the
fixed deck at degree 28 and does not depend on `n`.

The list for a pooled transition is
`Packed.pool u b n k (n-k)`. Its old-entry suffix is empty.
With (t=n-k), it consists of the first `min 2 t` copies
of the four-band pair and then copies of the one-band pair.
It is a prefix of the corresponding list at every larger
load `m≥n`. A finite product of linear factors
`1 + a*X + b*Y` with nonnegative coefficients increases
coefficientwise when another such factor is appended:
the original coefficient is retained through the constant
term, and the other contributions are nonnegative.
Induct on the appended list to compare the two products.
The same `rate` and the cancelled denominator then give
ordered normalized pooled transition coefficients on all
common output indices. The endpoint may have extra terms.
It still bounds the smaller row since all continuation
values are nonnegative. A common cutoff on `d` may be
applied to both rows.

For a fine row with fixed concrete cohorts, the tail of
old entries also forms a prefix in this sense. Its
successor lookup need not be stable in the load. As a
small example a moved count of eight has key `Capped`
when the capacity is seven, and key `FourBlock 2` when
the capacity is nine. Reusing endpoint coefficients
for a whole fine row requires an additional comparison
between those distinct successors. The proposed pool
row uses only the flag and output count in its successor
lookup and has no such cap transition.

## Backward common pool bound

Let `U_n = unitSize n > 0`. Use `Q_n/U_n` as the
normalized page, where `Q_n` is the natural-valued actual
page. For a proposed integer normalized bound `z`, actual
one-step charge `I`, raw successor sum `Y), and positive
stage denominator `D₀`, the exact rounded comparison is

```
roundUp n (I + upward Y D₀ + 12) ≤ U_n*z
  iff D₀*(I+12) + Y ≤ D₀*U_n*z.
```

This holds because both roundings are ceilings, (I+12)
is integral, and both scale factors are positive. Comparing
each ceiling to the integral target gives the displayed
inequality after multiplication by `D₀`. The formula
also holds at the terminal stage with `Y=0`.

Let `m` be the largest load in the chosen group. For each
stage and pool index take the maximum normalized invoice
`(I+12)/U_n` over loads in the group that contain that
index. To this maximum add the endpoint transition applied
to the common normalized successor values, then take a
single ceiling. Start with successor zero after the
terminal stage. Induct backwards. Every load's normalized
invoice is below the selected maximum. The cancellation
and coefficient order give that load's normalized transition
below the endpoint transition with the proposed successor,
using the induction hypothesis on the unchanged pool
output keys. The exact rounded comparison proves the
current normalized bound. A stage can retain its own
physical invoice witness. No equality of the invoices is
required. This is a joint maximum over the invoices and an
endpoint row bound on the continuation, so it can overpay
both simultaneously.

## Rough size and time consequences

For loads seven through ten, every positive successor has
output count at most (k+d≤n≤10). The fine next
lookup never uses its pool branch. The high-tail part of
a fine row is also zero, since it requires (k+d>10).
A restricted opening proof can omit the pool rows for
these loads. A global PageBelow interface can use the
mathematical fallback outside the support.

For the shared suffix pages two through ten, the dense
pool count over loads 11 through 28 is
(2·9·Σ_{n=11}^{28}(n+1)=6,642), including both flags.
An endpoint page at load 28 uses (2·9·29=522)
pool keys. The invoice maxima still need the original
per-load invoice values. The rate row checks change only
where the coefficient argument above is available.
This estimate excludes fine-page evaluations, stage-one
pool handling, bit size, and all temporary kernel values.

The original direct budget must be checked on the resulting
weighted openings. Endpoint monotonicity proves an upper
bound but does not determine its price. There is no booked
byte or μG improvement. No Lean was run.

## Numerical screen with separate fine pages

I evaluated all loads from 11 through 28 with the Python model
at `3c6b03246fcb4370ace06f8b7f796e4f4f17affb` and bank
pin `2a3215ed5d`. For each chosen interval, compute the
maximal normalized pool invoice at every active index and
stage. Use the last load's pooled row backward from stage
ten and round the normalized charge upward once. Compute
the fine pages separately at the actual load, giving them
that block's pool page at stages two through ten. Keep the
published ticks at loads one through ten and the fixed
projection and incomplete allowances.

I cross-checked the full-interval 522-entry shared pool
against a second invoice implementation. At a pooled
terminal cell the remaining count is `r=n-k`, so the
terminal lookup uses `min(n,k+d+r)=n` throughout its
sum. That implementation reads the same pool word at
`(s,n-s)`, uses per-date prefix maxima for the mass
bound, and builds only the pool projections. The two
shared pool arrays agree byte for byte as serialized
integer data. The SHA-256 is
`ac4907047faf1b147ddbd0dbf834b41593431f895437908780dc0c7a0c8242d1`.

The common cap is an aggregate result. Some individual
modeled fees exceed their old published row caps. To use
this proof need the companion aggregation with new row
allowances, not the old fixed per-row comparison. Separate
fine computations remain in the checker. Correspondence
to Lean, transition support, re-elaboration and kernel
resource measurements remain open. No venue package was
generated.

| Pool intervals | Suffix pool keys | Total direct ticks | Late allowance including fixed projection and incomplete |
| :--- | ---: | ---: | ---: |
| [11,28] | 522 | 834,891,728 | 1248.636909 μG |
| [11,14], [15,18], [19,23], [24,28] | 1,566 | 705,921,435 | 1125.641253 μG |

The single interval needs a looser internal late allowance.
It fits the previously proposed cap of 1326 with 81,121,080
ticks of room. The four intervals fit the published
direct allowance 723,140,559 with **17,219,124 ticks**
remaining. Their suffix pool key count is
(2·9·(15+19+24+29)=1,566), against 6,642 if stored
separately. Neither comparison uses new venue data or a
weakened endpoint. The direct opening profile test in
`LateLoadScaledPages2752.md` used the original fine and
pool model. Reusing those profile literals with the new
pooled inputs would need a new price check.

## Proof boundary using the existing schedule lemma

The coefficient comparison can reuse `Packed.branchEq` and
avoid a new unpacking proof. The intended internal statement,
in the namespace of `Sat.high`, is

```lean
theorem high_normalized_le
    {u b n m k cap : ℕ} {A : Deck} {Qn Qm : Page}
    (hu : Width u) (ok : Agrees A 28 u b)
    (hk : k ≤ n) (hn : n ≤ m) (hm : m ≤ 28)
    (hQ : ∀ o s, s ≤ n →
      (Qn.pool o s : ℚ) / unitSize n ≤
      (Qm.pool o s : ℚ) / unitSize m) (i : Bool) :
    (high u b n A Qn i k cap : ℚ) / Packed.scale u b n (unitSize n) ≤
      (high u b m A Qm i k cap : ℚ) / Packed.scale u b m (unitSize m)
```

For each load `r` define the continuation for the schedule at
indices `e,l) to be zero unless `cap≤e+l` and
`k+e+l≤r`. Otherwise use the rate dot product with
`Qr.pool`, divided by `denominator b (k+e+l)` and
`unitSize r`. Expand the valid dot product by `byPacket`.
Every rate is natural, and every output index of a valid
smaller dot product satisfies `s≤k+e+l≤n`. Thus
`hQ` suffices inside the smaller support. Outside it, the
smaller continuation is zero and the larger one is
nonnegative. The order is therefore pointwise on all
`Nat × Nat`.

Apply `Packed.branchEq` with `s=unitSize r` and the
right-cut continuation, using `Larger.poolRowsEq` and
`Packed.rightCut` to identify `Sat.high`. The normalized
sum is now an existing `schedule` over the fraction map
of `Packed.pool u b r k (r-k)`. For fixed nonnegative
pairs, `visit` takes a nonnegative function to another
and is monotone under pointwise order. It also dominates
its input pointwise, by dropping its two nonnegative
additional summands. Induction on the list lifts all three
facts to `schedule`. The defining recursion gives
`schedule (xs ++ ys) F = schedule ys (schedule xs F)`
by induction on `xs` generalizing `F`. Apply monotonicity
to change continuations on the smaller list. Then apply
the domination fact to the appended suffix to obtain the
larger row. This proof never assumes equal packed radices
for two different loads. The statement is an intended
Lean transcription boundary, pending the normal build and
proof audit.

## Combining endpoint pools with other comparisons

I recomputed the origin vectors using the four pooled intervals and
then re-priced the published-cap origin profiles from
`LateLoadScaledPages2752.md` at dyadic scale `2^13).
The 54 adjusted row fees recovered exactly the prior four-interval
calculation, and the 12 load 7–10 vectors still use the original
model. These are exact minima over contiguous profile blocks for
the selected pooled intervals. They do not count the four pool
templates as opening profiles.

| Allocation | Low blocks | Direct opening profiles | Direct ticks | Balance slack |
| :--- | ---: | ---: | ---: | ---: |
| Published Joint | 17 | 13 | 736,101,188 | 1.502293 μG |
| Tight Joint | 6 | 5 | 847,246,474 | 29.897179 μG |
| Tight Joint and old direct cap | 4 | 18 | 723,084,800 | 35.248018 μG |

The old direct cap requires 18 opening profiles in this model.
The best 17-profile direct total is 725,045,628 ticks. Without
the pooled sharing approximation the earlier screen needed only
eight profiles at the old direct cap. The new storage cut thus
has a concrete tariff tradeoff. With tighter Joint and adjustable
direct caps, eleven low plus direct blocks are sufficient, with
the best ten-block option exceeding the balance by 13.847779 μG.

The normalized tail inequality also permits substituting the
endpoint high-tail grade in the fine rule. I tested this on load
24 in the last interval, pages 2–9, while keeping the previous
shared pool and exact local fine low terms. For that load the
three width costs become 87,193,719, 29,678,546 and 272,622
ticks. With the load-specific fine tails the costs are 31,768,133,
10,363,949 and 94,078. The increase of 74,918,727 ticks at
load 24 alone exceeds the four-interval route's 17,219,124
old-cap margin. In the old-cap schedule, share the pooled
values and keep the load-specific fine tail coefficients.

## Sharing exact high dots while retaining the fine tails

The pooled-interval route can share its bank products without
widening the load-dependent fine high weights. Within an
interval, the input to the `high` dot product at load `n`
has the form `fun o _ s => unitSize n * E(o,s)`. For fixed
`u,b,k,e,l,i`, apply `byPacket` to the whole dot. It is a
finite sum of natural coefficients multiplied by these inputs.
Distribute the common `unitSize n` out of the sum. The
remaining dot depends on the shared pool page and the fixed
bank, and has no load parameter. Rate-index validity for a
request follows from `k+e+l≤n≤28`. Keep the original
triangle coefficients, the cut and the decoder at the actual
load, then restore the common `unitSize n` factor before
rounding. When `Sat.high` is expressed as a difference of
two prefix rows, the same identity follows by distributivity
of natural multiplication over truncated subtraction. Both
computations therefore have the same natural successor sum
before either upward rounding.

The optimization precomputes each nonempty pool-output dot
once per block, stage, flag and supported degree address.
Every fine high-tail lookup uses a subset of that table.
No comparison of two different loads' high coefficients
is needed, so this does not incur the 74,918,727 tick
inflation above.

I counted the occupied addresses in `read_banks` at
`2a3215ed5d`, using the model's pooled bank format which
already combines the relevant intra-degree entries. For
pages 2–9, each flag, `k≤n` and `0≤d≤n-k`, count the
number of nonzero bank entries at `(flag,k,d)`. For the
fine-tail subset also restrict to `k≤10` and `k+d>10`.
Each shared interval uses its largest load for the address
range. Stage ten has no continuation. The table gives exact
static support counts for that bank format.

| Address domain | Separate loads, nonempty dots | Four pools, nonempty dots | Separate bank products | Four pools, bank products |
| :--- | ---: | ---: | ---: | ---: |
| All pool-output addresses | 61,152 | 15,264 | 1,900,656 | 499,120 |
| Fine-tail subset | 29,952 | 7,536 | 1,024,656 | 265,264 |

The second row is included in the first. These counts do
not include the remaining per-load triangle weights, rate
bank decoding, or any of g6elm's distinct fine low dot
optimization. A Lean implementation would need the
proved equivalence of the pooled bank format at this
boundary and a kernel measurement. The optimization is
an equality on the tested four-interval proof plan, with
the same modeled 705,921,435 direct ticks.
