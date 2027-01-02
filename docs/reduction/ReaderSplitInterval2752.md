# At most eight consecutive splits suffice for each Product row

W21.63 refines the PC, PQ and W21.62 route. It uses a smaller
set of states for numerical checking and then constructs a full
Receipt at the same offers and guard. Keep the public Supported
predicate, the payment for every offer, all physical comparisons
and the original scalar branch. The price below needs no change
of the cap, widths, cells, quotas or rounding.

## A closed set

Use Uniform2752FinalPProductStore, Receipt and CellCommon at
315d20a4c. With their opens, in Uniform2754.ChainDetailed.Product
put

~~~lean
def needed (j : ℕ) (s : Mix.State) : Prop :=
  1 ≤ s.k + s.y ∧ s.k + s.y ≤ 8 ∧
  (j = 1 → s.k + s.x + s.y ≤ 8)
~~~

At stage zero every supported state qualifies. Add to
ReaderMetadata2752.GoodGroups the finite check e.b < k+m
for every edge of every actual group. It holds for all 5138
edges, including those with flat weights only. Carry over
e.a + e.b ≤ k+m and the offer eligibility k+m ≤ 8. For a
successor of a listed term, nextStateKXY has

    k′ + y′ = (k+m−a−b) + a = k+m−b ∈ [1,8].

For a step from stage zero, x′ = y+b = b, so
k′ + x′ + y′ = k+m ≤ 8 as well. The proof includes zero
weights and does not delete any successor from the offer list.
An empty group has no successor. Thus the successor is needed
whenever its parent is supported. Keep the PM checks establishing
ordinary support and weight nonnegativity even for omitted rows.

Write d = x+y and enumerate by x. Keep

    max(0,k+d−8) ≤ x < d + (if k > 0 then 1 else 0).

Indeed y = d−x, so the lower endpoint says k+y ≤ 8 and
the upper endpoint says x ≤ d and k+y ≥ 1. At stage 1 also
require k+d ≤ 8. The interval has length at most eight.
For k = 0 its length is min(d,8). For k positive and k+d ≤ 8
it is d+1 ≤ 8. Otherwise it is 9−k ≤ 8. This includes the
empty interval at k = d = 0. Retain absolute x in contract
addresses. In particular when k+d = 9 the first packed entry
is x = 1. Treating its index as x = 0 would change the successor.

## Completion of the page

Here is the proposed translation lemma. H need only certify
the numerical rows retained by the interval calculation.

~~~lean
theorem complete_needed {q : ℕ} (H : Page) (O : Offers)
    (G : Mix.State → ℕ → ℚ)
    (nz : ∀ j, j ≤ 11 → ∀ s, Supported q j s → needed j s →
      ∀ r, r ≤ 48 → 0 ≤ H j s r)
    (anti : ∀ j, j ≤ 11 → ∀ s, Supported q j s → needed j s →
      ∀ r, r < 48 → H j s (r+1) ≤ H j s r)
    (wt : ∀ j, j < 11 → ∀ s, Supported q j s →
      ∀ it ∈ O.items j s, 0 ≤ it.wt ∧ ∀ p ∈ it.succ,
        Supported q (j+1) p.1 ∧ needed (j+1) p.1 ∧ ∀ ν, 0 ≤ p.2 ν)
    (step : ∀ j, j < 11 → ∀ s, Supported q j s → needed j s →
      ∀ r, r ≤ 48 → StepHolds H j s r (O.payment j s) (O.items j s))
    (last : ∀ s, Supported q 11 s → needed 11 s →
      ∀ r, r ≤ 48 → G s r ≤ H 11 s r) :
    ∃ V : Page, Receipt q V O G ∧ V 0 = H 0
~~~

Build the page downwards. Begin with H. At stage 11 leave
needed states unchanged. For each other state s use the same
value at every lane, the sum of |G s r| over 0 ≤ r ≤ 48.
It is nonnegative, antitone and above the guard at every
required lane. At a stage j from 10 down through 1 let W be
the page already constructed at later stages. Leave needed
rows unchanged and on every other row put, at every lane,

    ∑ r ∈ Finset.range 49, |stepSum W (j+1) r (O.payment j s) (O.items j s)|.

This is nonnegative, antitone and dominates each summand before
absolute value. Multiplication by 2^68 only increases it, giving
StepHolds. The value depends on the full next stage, so no
assumption on monotonicity of an omitted row is involved.

For every needed supported row, all its successors are needed
by wt. Each successor read therefore still equals its H value.
Apply stepSum_mono' with their equality in the direction W ≤ H,
then step. A one-stage update leaves every later row unchanged.
Induct on the number of completed stages with these invariants
and equality to H on every needed row. Keep stage zero literally
H at all states, including unsupported ones. All supported rows
there are needed, so the same argument applies. Project wt to
the old Receipt.wt and use nz, anti and last on the unchanged
rows. This proves the statement. The completion is a logical
witness and need never be evaluated by the numeric checker.

For each of the 33 CellData consumers first retain the raw page H
as pageOf the reduced bank with arbitrary defaults outside the
needed set. Restrict the lane extraction and well-formedness
arguments of receiptOfCellChecks to needed rows. Its uses of
successor well-formedness are covered by wt. Use the completed V
in the receipt arguments. In LRootGe9 the only occurrence of V
is V 0 (rsRoot j) r for j.val < 8. Rewrite by V 0 = H 0 before
any closed root comparisons. For j.val ≥ 8 the scalar formula
is unchanged. Keep the old scalar hypotheses and root cost proof.
Simply returning a Receipt on the defaulted H would be invalid.

## Replay

Make empty.py as in ReaderEmpty2752 at 68992108b, and use its
original report as rows.

~~~sh
python3 -I -B docs/reduction/scripts/ReaderSplitInterval2752.py < "$scratch/empty.py" > "$scratch/interval.py"
python3 -I -B "$scratch/interval.py" "$rows"
python3 -I -B docs/reduction/scripts/ReaderIntervalCuts2752.py
~~~

The interval script and its output have SHA-256 respectively
cc01271f5d7c9fb3a467978c7aac870a65b3ef977f3f587d232f3742eefcbac0
and d72c15c119c0af1148564aee46742247344e02b046aa1bf0001cf00e3e5622ed.
The 1197079 merged terms include 144976 empty and 184093 constant.

ReaderIntervalCuts2752 checks both edge inequalities on all
5138 entries, the stage-zero edge restriction and the interval
length in every case. The replay uses only one bundle per row.
A missing required successor would fail the dictionary access.
Both the explicit address check and the equality to the expected
state set at the end of each stage are important. The stage 4
lookup still uses the complete original address in the paired
cache. All 33 cells agree with the old report and separate root
targets, giving total 84-row values 28079.496725589,
9623.986783155 and 7034.283003746 μG.

| Quantity | W21.62 | Interval |
|---|---|---|
| Guard | 13566 | 12521 |
| Offer | 89283 | 84015 |
| Projection | 533522 | 503446 |
| Contract | 63537 | 59915 |
| Schedule | 16439 | 12945 |
| Edge visits | 822160 | 798954 |
| Rows with splits | 274809 | 247038 |
| Slices | 7086 | 6763 |
| Quartets | 2003 | 1979 |

## Incremental price

At 112 B per quartet save 2688 B, keeping the same stream
assembly and reserve. Allow 26688 B for closure, receipt
completion, the restricted checks and root rewrites. Net
+24000 B after W21.62, 0 μG. The smaller guard and schedule
counts require a proof of PM over all supported states.
Keeping numerical metadata checks over omitted offer schedules
could consume that part of the estimate.

For a sensitivity take the PC guard, offer and contraction
prices of 3199.815, 1704.795 and 5372.37 CPU seconds. Scale
half of each with guard count, schedule count and edge visits
respectively, giving 380.23 seconds saved together. Reserve
80.23 seconds for the strengthened group check and integration.
Net −300 CPU seconds, with no further weighted arithmetic
or launch credit. At zero displacement this costs 80.23 seconds.
Keep the numerical fallback on every supported row if the
completion interferes with root reduction or if checking the
larger logical page is expensive. No Lean measurement is implied.
