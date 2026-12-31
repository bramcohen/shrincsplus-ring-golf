# Only two Terminal rows per state

Sharpen [TerminalThree](TerminalThree2752.md) at 8311a0c66 by
discarding the all-Z row whenever n = q−k is positive. Use exactly
the two indices min 1 n and min 2 n, with a single evaluation if
they agree. This leaves **24 rows including flags** at q = 6.
There is no new μG charge.

For n = j+1 the all-Z polynomial is Z(j) times one factor. That
factor is Z₄ for j=0, Z₂ for j=1 and Z₁ otherwise. Each is below
Y₄, since its coefficients are at most (8d,2d) whereas Y₄ has
(8d,8d). Hence the all-Z polynomial is below Y(1) Z(j). This
argument is independent of the bound on the spare.

```lean
theorem zero_to_one (u b q k : ℕ) (hk : k < q) :
    Below (arrivalPoly (peakWindow q k 0) u b q)
      (arrivalPoly (peakWindow q k 1) u b q)
```

Having reduced to three choices, use zero_to_one when y=0 and
k < q. At k=q both reduced indices are zero. At y=1 or 2 and
y ≤ q−k the corresponding index is unchanged. Each reduced index
is legal. Thus in Reuse.Later.Six,

```lean
theorem tagged_two (u b q : ℕ) (F G : CountFee)
    (hs : num u b ≤ 2 * (den u b / 4096)) :
    TaggedCount u b q F G ↔ ∀ k ≤ q, ∀ h,
      max (countRun u b q F h (peakWindow q k (min 1 (q-k))))
          (countRun u b q F h (peakWindow q k (min 2 (q-k)))) ≤ G h k
```

Use the same line-payment monotonicity as for tagged_three. For
n ≥ 2 the two rows share Y₄ Z(n−2). Their remaining factors are
respectively one Z factor and Y₂. This saves work in constructing
the pair. In general neither row coefficientwise dominates the
other. For n=2, u=16, b=5, q=3 and k=1, the early linear
coefficients are 16 and 8. The late linear coefficients are 10
and 12. A further reduction to one row needs information on the
thinning rates or continuation.

The second half of `python3 -I -B docs/reduction/scripts/TerminalThree2752.py`
checks the stronger comparison for the same 1,030,680 coefficients
as the first. The retained row counts for q=3 through 6 are now
12, 16, 20, 24 respectively.
