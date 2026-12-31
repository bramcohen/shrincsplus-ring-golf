# Reindex the factors different from one in a partial parent map

In Contacts.RootElim.Model preserve the statements at 9d3caf2bf.

```lean
theorem prod_tails (a : ι → ℚ) (g : ι → Option ι)
    (inj : ∀ y y' x, g y = some x → g y' = some x → y = y') :
    ∏ x ∈ tails g, a x = ∏ y, (g y).elim 1 a

theorem inner_le (h : M.Hyp H P) (P0 : ∀ y, 0 ≤ P y) (v : ρ) (N : Finset ι) (b : ι → ℚ)
    (b0 : ∀ y, 0 ≤ b y) (bP : ∀ y, b y ≤ P y) (C : Finset (Conf ι))
    (hC : ∀ cv ∈ C, cv.1 ∈ M.Mon v ∧ (∀ y x, cv.2 y = some x → x ∈ cv.1) ∧
      (∀ y y' x, cv.2 y = some x → cv.2 y' = some x → y = y') ∧ (∀ y, cv.2 y ≠ none → y ∈ N)) :
    ∑ cv ∈ C, term M v N b cv ≤ H v * ∏ y, (if y ∈ N then (b y + M.Δ v y) / M.B else 1)
```

For each x in tails g choose f x with g (f x) = some x. Equality
of chosen heads forces equality of their tails by applying g. For
surjectivity on factors different from one, a head y contributing a value other
than one cannot map to none. If g y = some x, then x is in tails g,
a x differs from one, and injectivity on occupied edges gives f x = y.
The corresponding factors are equal even if a x is zero. Apply
prod_bij_ne_one. No parent has to be chosen outside tails g, including
when the underlying type is empty.

In inner_le keep the original extension to all admissible pairs with
the containment indicator, using nonnegativity on the extra terms.
Sum by parent map first. For fixed g filter the monomials by containment,
pull the common product of phi out on the right and apply selection
after increasing b to P inside each monomial. This uses positivity
of the denominator and nonnegativity of the coefficients and factors.
Multiply the resulting bound by the nonnegative phi product. Reindex
the selected tail product by the preceding identity, then combine
the two products pointwise. The resulting summands are nonnegative
so the sum extends to the independent parent choices in T. Expand
the finite product of sums. At each head outside N the only term is
one. In N the empty choice contributes b y / B and each occupied
choice x contributes a x times δ x y / B. This gives the required
factor. Grouping at fixed g avoids a separate equality of double sums.
