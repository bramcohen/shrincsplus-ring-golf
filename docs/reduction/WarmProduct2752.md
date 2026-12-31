# Warm as an exact age-preserving block product

Work at cee444f0a in Adjusted.Tight.Forward with the
[Warm transition](../../src/Uniform2754ChainWarmProofForward.lean)
and Uniform2754.BlockFold. Use one Row type for all seven blocks.
A fine row retains the full age counts and marks. A loose row retains
the live count and uses the existing fallback. Preserve the supplied
policy K. Redirecting additional fine rows to loose would require a
separate invoice. No such redirection occurs here.

```lean
def warmBlock (u k q : ℕ) (A : PairCharges) (K : PolicyRow) (p : ℕ) :
    Uniform2754.BlockFold.Kernel Row ℚ :=
  fun V r => push u k q A K p (fun g => g r) V

theorem warm_dual (u k q : ℕ) (A : PairCharges) (K : PolicyRow)
    (p : ℕ) (f : SumAt Row) (V : Row → ℚ) :
    push u k q A K p f V = f (warmBlock u k q A K p V)

theorem warm_product (u k q : ℕ) (A : PairCharges) (K : PolicyRow)
    (p : ℕ) (f : SumAt Row) (V : Row → ℚ) :
    traverse u k q A K p f V =
      f (Uniform2754.BlockFold.foldVal (warmBlock u k q A K) (List.range p) V)
```

Expand arrive and rank. On a fine input the function fed to f sums
planned arrivals. At n below k each compressed key supplies a sum over
j weighted by the two rank charges, using chooseRow on Key.next at
marks zero and one. At n ≥ k it contributes zero. On a loose input
it reads only the fallback at the live count. In either case evaluating
the push at a point evaluation functional gives exactly that function
at the point. Thus warm_dual holds for arbitrary f, even nonlinear f.
Use function extensionality and cases on Row to handle match reduction.

For any block kernel the fold of xs followed by ys is the fold of ys
on the result for xs, by induction on xs generalizing the vector.
Induct on p generalizing f. The zero case is definitional. At p+1
the recursive traverse calls p with the pushed f. The induction
hypothesis computes its vector, then warm_dual moves the new block
onto the end. Use range (p+1) = range p ++ [p] and the fold identity.
No monotonicity or finiteness of Row is needed.

Specialize to the seed functional and eval at zero. In invoice replace
each traverse by the right side of warm_product to define warmInvoice.
Use invoiceExact and sum congruence to conclude

```lean
theorem warm_invoice (unit : ℕ) (i : Fin 28) (hi : 3 ≤ i.val+1) (K : Local) :
    localCharge unit i K = warmInvoice unit i K
```

All multipliers and summation indices are identical, hence the
additional bill is exactly 0 μG for every eligible load and policy.
This identifies the scalar target of a shared evaluator. Computing
the function by recursion without memoization still repeats subtrees.
