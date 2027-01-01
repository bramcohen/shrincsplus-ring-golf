# Stopping at the first discard, then mixing Product roots

Use Uniform2752FinalPProductStore and open Uniform2754.ChainDetailed,
Uniform2754.ChainDetailed.Product, Uniform2754.ChainCompact and Finset.
Fix q,u. D is any set of states at each depth, including the forward
closure of positive detailed roots under the actual lists of reads.
Only lanes 0 through 48 require checks. X is a detailed continuation
in page units, V is the proposed upper page. A coarsened page has form
V j s r = U j (key j s) r. The inequality must hold at **each**
detailed state in the fiber. The least integer choice is therefore
the maximum of those states' rounded local costs at the same lane,
after substituting the already coarsened child page.

```lean
structure Row where
  pay : ℚ
  items : List Item

def Safe (D : Sparse) (j : Nat) (a : Row) : Prop :=
  ∀ it ∈ a.items, 0 ≤ it.wt ∧
    ∀ p ∈ it.succ, D (j+1) p.1 ∧ ∀ i, 0 ≤ p.2 i

theorem local_le (D : Sparse) (j r : Nat) (a : Row) (ok : Safe D j a)
    (X V : Page) (le : ∀ s, D (j+1) s → ∀ i, i ≤ 48 → X (j+1) s i ≤ V (j+1) s i) :
    stepSum X (j+1) r a.pay a.items ≤ stepSum V (j+1) r a.pay a.items

theorem stopped (D : Sparse) (A : Nat → Mix.State → Row) (X V : Page)
    (guard : ∀ s, D 11 s → ∀ r, r ≤ 48 → X 11 s r ≤ V 11 s r)
    (safe : ∀ j, j < 11 → ∀ s, D j s → Safe D j (A j s))
    (tree : ∀ j, j < 11 → ∀ s, D j s → ∀ r, r ≤ 48 →
      2^68 * X j s r ≤ stepSum X (j+1) r (A j s).pay (A j s).items)
    (check : ∀ j, j < 11 → ∀ s, D j s → ∀ r, r ≤ 48 →
      StepHolds V j s r (A j s).pay (A j s).items) :
    ∀ j, j ≤ 11 → ∀ s, D j s → ∀ r, r ≤ 48 → X j s r ≤ V j s r
```

In local_le cancel the identical payment. Compare each offer by its
nonnegative weight. For each edge apply le at the flat lane zero and
at each of the twenty shifted lanes, all bounded by cl_le. Multiply
by the nonnegative coefficient and sum. In stopped induct on 11−j.
At zero use guard. At positive distance concatenate tree, local_le
using the induction hypothesis, and check. Cancel 2^68.

To instantiate tree on the numerical recurrence use exact stepSum
divided by 2^68, giving equality. For the physical claim one still
needs the labelled-prefix comparison in [Product steps](Uniform2754WorkerThreeProductSteps.md).
In particular the entire first-discard class is paid once in pay.
Do not also recurse on those edges. The same pay appears in all lanes
because a failed class drops the threshold. Quota mixing on an earlier
prefix leaves this constant alone since its weights sum to one.
A separate physical guard comparison is required. This theorem lets
one reuse that comparison with a new upper page.

## Entry

```lean
def root (k : Nat) : Mix.State := ⟨k,0,0,0,0⟩
def readFee (u : Nat) (X : Page) (k : Nat) :=
  if u = 16 then X 0 (root k) 16
  else (15 * X 0 (root k) 16 + 67 * X 0 (root k) 17) / 82

def entryMix (q u : Nat) (T : Nat → ℚ) (L : Nat → ℚ) :=
  ∑ i ∈ range q,
    let k := i+1
    let prob : ℚ := ((q.choose k : ℚ) * ((u-1 : Nat) : ℚ)^(q-k)) / (u:ℚ)^q
    prob * (if 8 < k then T k / 2^244 else (39/40 : ℚ)^(q-k) * L k / 2^172)

theorem mix_le (q u : Nat) (T B L U : Nat → ℚ)
    (high : ∀ k, 8 < k → k ≤ q → T k ≤ B k)
    (low : ∀ k, 1 ≤ k → k ≤ min q 8 → L k ≤ U k) :
    entryMix q u T L ≤ entryMix q u B U

theorem fee_le (u k : Nat) (X V : Page)
    (h : ∀ r, r ≤ 48 → X 0 (root k) r ≤ V 0 (root k) r) :
    readFee u X k ≤ readFee u V k
```

For u=16,32, iid uniform starts put exactly k at the target site
with the displayed binomial probability. At k=0 the site's score
vanishes by siteRawScore_eq_zero_of_rootHits_zero. For 1≤k≤8 use
stopped at the root. Use lane zero for the mean and fee_le for the
fee. Both coefficients in the width-32 interpolation are positive.
At k>8 use the separate scalar upper bound for both columns. Each
remaining multiplier is nonnegative, giving mix_le by termwise
comparison. T and B here are scalar numerators in units of 2^−244.
There is no entry discount on this branch. The definition prices one
site before any external width or load multiplier.
