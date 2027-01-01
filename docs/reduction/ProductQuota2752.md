# Generating quota rows and moving the shift through a rank contraction

Import Uniform2752FinalPProductPairsV2 and Uniform2752FinalPProductStore.
Open Uniform2754.ChainDetailed.Product, Uniform2754.ChainDetailed,
Uniform2754.ChainCompact, Short2755.Primary.RootGame,
Short2755.Primary.RateAudit and Short2755.Primary.RootGame.Alias29.

For every retained block-three row let s be min(q,q−n+w+t). Generate
the four probabilities from the analytic law at this s, before losing
the older count or merging dates. In particular a coarser state must
take a maximum over full local offers. It cannot substitute the quota
at just one representative without a separate comparison.

```lean
def entry (i : Nat) (x : ℚ) := (i, x.num.toNat, x.den)
def row (u q s : Nat) :=
  let f := analyticQuotaU u q s
  [entry 0 (f 0), entry 1 (f 1), entry 2 (f 2), entry 3 (f 3)]

theorem fraction (x : ℚ) (hx : 0 ≤ x) :
    (x.num.toNat : ℚ) / x.den = x

theorem quota_ok (k : Fin 3) (q : Nat) (lo : 2 ≤ q) (hi : q ≤ 28) :
    checkQuotaTable (Event.width k) q (row (Event.width k) q) = true

theorem quota_seen (q s : Nat) (u : Nat) :
    row u q s = row u q (2 * max 1 (s / 2))
```

For fraction, cast Int.toNat_of_nonneg using Rat.num_nonneg, then use
Rat.num_div_den. Apply List.all_eq_true to the range in quota_ok.
Each denominator is nonzero. Each shift filter picks one entry and
analyticQuotaU_nonneg gives the premise of fraction. A zero numerator
is harmless since rawOffersExact omits it. The vector has total one
by analyticQuotaU_sum_eq_one. For quota_seen the only occurrence of
s is in tauIdx, through max(1,⌊s/2⌋). Normalizing the index twice
gives the same value. The claim allows s>q because the analytic
function is total. For a stored page and 2≤q, s≤q implies the
normalized index is still ≤q. Thus at most ⌊q/2⌋ rows suffice,
with exactly zero additional charge.

## Rank lanes

```lean
theorem early (r v : Nat) (h : Int) :
    cl (cl r v) h ≤ cl r (h + v)

theorem early_cost (V : Page) (anti : AntiLane V) (j : Nat) (s : Mix.State)
    (r v : Nat) (E : Nat → ℚ) (nn : ∀ i, 0 ≤ E i) :
    laneMix V j s r v E ≤ laneMix V j s (cl r v) 0 E
```

At lane zero both sides of early are zero. At positive r, r+v is
positive. The first clamp can only lower it. Add h and use monotonicity
of the clamp into [0,48]. At r=48, v=1 and h=−1 the left side is
47 and the right side 48, so equality is false. Reverse the comparison
using AntiLane.le and cl_le for each of the twenty shifted terms.
Multiply by its nonnegative edge weight and add. The flat term at zero
is identical. This justifies upper pricing with a single contracted
rank vector and a subsequent quota read. The pinned generator already
uses that order, so this lemma adds no charge to that baseline.
It does not license another clamping step between the rank shifts.
