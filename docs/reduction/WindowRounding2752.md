# Lifting rounded checkpoints through a projection

[WindowProjection](WindowProjection2752.md) gives exact equality.
For a cap we can relax both halves of its test. Cover each concrete
choice by one stored choice after grouping. Extra stored choices
are safe for this direction, at a possible price in the final bill.

## Domain of rounding

The generic RoundsUp predicate at cee444f0a quantifies over every
continuation. Coefficientwise upward rounding alone cannot prove it
on ℚ. Take one state, one choice and continuation −1. A coefficient
1 + 2⁻⁵¹ rounds up on the normalized 50-bit grid to 1 + 2⁻⁴⁹,
whose product with −1 is strictly smaller. In fact for one linear
row testing each positive and negative unit vector forces equality
of all coefficients. RoundsUp itself needs no change. We transfer
Reach directly, keeping the sign invariant inside the induction.

## Statements

In Uniform2754.BlockFold.WindowProduct at c810fb670, with Finset open,

```lean
variable {H S A C B : Type} [Fintype H] [Fintype S] [DecidableEq S]
  [Fintype A] [Nonempty A] [Fintype C] [Nonempty C]

def Covers (π : H → S) (M : H → A → H → ℚ) (N : S → C → S → ℚ) : Prop :=
  ∀ x a, ∃ c, ∀ s, pushWt univ π (M x a) s ≤ N (π x) c s

theorem cover_best (π : H → S) {M : H → A → H → ℚ} {N : S → C → S → ℚ}
    (h : Covers π M N) {V : Vec S ℚ} (hv : ∀ s, 0 ≤ V s) :
    Vle (best M (V ∘ π)) (best N V ∘ π)

theorem cover_reach (π : H → S) (M : B → H → A → H → ℚ)
    (N : B → S → C → S → ℚ) (h : ∀ b, Covers π (M b) (N b))
    (nn : ∀ b s c t, 0 ≤ N b s c t) (bs : List B)
    {V G : Vec S ℚ} (hv : ∀ s, 0 ≤ V s)
    (r : Reach (fun b => best (N b)) bs V G) :
    Reach (fun b => best (M b)) bs (V ∘ π) (G ∘ π)
```

## Proof

At x take an exact_selector for the concrete task, then the single
witness c covering its selected row. Apply project_row and compare
the sums term by term using hv. Apply row_le at c. Choosing a
different c per exit would be unsound. The concrete row (1,1)
against stored rows (1,0), (0,1) passes that weaker check but returns
2 against a best price of 1 on the all-ones continuation.

Induct on bs generalizing V. In the empty case evaluate the stored
inequality at π x. In the step case unpack the stored witness U.
Its pullback is the concrete checkpoint by cover_best and the stored
step evaluated at π x. Each U s is nonnegative since any selected
stored row sums nonnegative products and is bounded by U s. Apply
the induction hypothesis starting at U. This proves the transfer
without needing a global order comparison on signed continuations.

For a concrete initial price vector bounded by V ∘ π, use
reach_mono_left with best_mono for nonnegative concrete rows, then
fold_bound with nonnegative entry weights. This last use of monotonicity
does need a sign proof for the concrete coefficients. Neither the
transfer nor the sign proof supplies a numerical cap.
