# Normalize the five direct proof failures at the source boundary

At 9526854db keep all external statements unchanged. The first probe
at 275c88ebb showed four modules with proof errors and one excessive
kernel memory use at FixedUnit.total_eq.

* In SourceBlockDigit2752, simplify block_eval at both arguments
  and use one_pow. At R = 1 the second argument of blockMass is
  1^(q+1) = 1. Thus the radix is precisely the local R of incoming.
  The reversed digit equation is the desired coefficient.
* In SourceFixedPowers2752 rewrite eval_mul in the slice_bound
  hypothesis as well as the goal. The three evaluations then have
  the same association. Exponent monotonicity applies after k+l+t=q.
* In SourceSleepIndex2752 use Polynomial.X throughout the definition
  and step proof. The product by X shifts coefficient N−y one
  position when y < N. The constant term contributes 2048 times
  the original coefficient. Here the unqualified X can resolve to
  a function on naturals.
* In SourceTicketSupport2752 reduce the constructor match before
  splitting the inner if. For split c test k ≤ c*h explicitly.
  In the sum branch iterate the preserving operation from x or the
  recursively cooked smaller-fuel row, then apply scaling and sum
  closure. In the other branch retain x. For rear use the condition
  on the actual first loss i explicitly, as in finalOk. A qualifying
  singleton uses cooked, and otherwise the layer induction applies.

## The final addition

In the FixedUnit context use the two claims

```lean
private theorem atZero (R : ℕ) (i : Fin 3) (q : ℕ) :
    divisor R i q 0 = populationUnit R i q 7
private theorem joinScaled (a b c u v : ℕ)
    (eq : (↑(a*b) : ℚ) / u = (b : ℚ) / v) :
    (b : ℚ) / v + (c : ℚ) / u = (↑(a*b+c) : ℚ) / u
```

The first identity reduces deckUnit at seven to rowUnit and
rollUnit at zero to the same rowUnit. Prove it before specializing
R. The second follows by casting the sum, distributing division,
and rewriting the first summand. Specialize with a the factor at
seven, b the position-zero numerator, c the terminal mass at seven,
u the first population unit and v the divisor at zero. Use atZero
in the denominator of rescale at seven. The statement follows by
application with no rewriting under the two closed grid expressions.
All positivity obligations remain in rescale. This is a memory
experiment pending a new queue run.
