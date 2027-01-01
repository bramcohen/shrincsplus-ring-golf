# Terminal pilot for all loads

Use the existing Six namespace and declarations from
[SixRun](../../src/Uniform2754ChainRadiusProofJointShiftLightSixRun.lean)
at cee444f0a. This implements the first matrix identity of
[FoldPlan](FoldPlan2752.md). Keep every input to incomingWord,
including the entire local Window. The outgoing index has no
follow-alongs.

```lean
def exits (q : ℕ) : Finset (Bool × ℕ) := univ ×ˢ range (q+1)

def unitFee (t : Bool × ℕ) : CountFee :=
  fun a s => if (a,s) = t then 1 else 0

def terminalRow (u b q : ℕ) (h : Bool) (w : Window) (t : Bool × ℕ) :=
  countRun u b q (unitFee t) h w

theorem terminalRow_eq (u b q : ℕ) (F : CountFee) (h : Bool) (w : Window) :
    countRun u b q F h w =
      ∑ t ∈ exits q, terminalRow u b q h w t * F t.1 t.2
```

For any s ≤ q and a flag a, the sum of unitFee t a s times
F t.1 t.2 over exits q is F a s. Only (a,s) contributes, and it
belongs to the product. At fixed n with w.k + w.x + n ≤ q every s
in the dot sum satisfies s ≤ w.k+n ≤ q. Substitute this identity in
both terms at s, distribute rates through the finite sums, and combine
the two sums termwise. Commute the s and t sums. This proves

```lean
theorem dot_exits (u b q k n e : ℕ) (i j : Bool) (F : CountFee)
    (hk : k+n ≤ q) :
    dot u b k n e i j F =
      ∑ t ∈ exits q, dot u b k n e i j (unitFee t) * F t.1 t.2
```

The multipliers in lineCost depend on n, e and the window but are
independent of t. Distribute them and commute the e and t sums in
the active branch. In the other branch all line costs are zero.
Commute n and t in countRun and factor F t.1 t.2 out of the n sum,
giving terminalRow_eq. Thus each inequality of TaggedCount can be
checked by one such row, with exactly the same guards and quantifiers.
No validity assumptions on q, u or the window enter this identity.
The physical comparison runUpper retains its own hypotheses.

This is an exact specification of the coefficient for each of the
2(q+1) exits. A production evaluator should compute all entries
together from the rate table. Evaluating countRun on separate unit
vectors is a reference definition with no timing claim.
