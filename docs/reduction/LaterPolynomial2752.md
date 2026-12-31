# Compute the later fees from the selection polynomial

In Uniform2752RetainedFeeWord on 7caa32611 use TK from
Uniform2752InteriorBandTariffCheck and open Uniform2752InteriorBandTariff.
Drop the stored later field of Inputs. Use proposals with types

```lean
def laterRow (c : Nat) : List (List Nat × Nat)
def laterFee (P : Nat → Nat) (t : Nat) : Nat
def fee (P : Nat → Nat) (j t : Nat) : Nat
```

For each distinct coverage c in coverage(29) at dates 0 through
35, map polynomial TK 29 c to the following entries. For term (K,a)
take the list of code values of K and the coefficient
a times 65536^(4−length K) times the multiplicity of the empty
prescription. This multiplicity is the second component of the
first entry of parts K. Indeed each enumeration starts with zero
choices, so the first vector is all zero, including the unique
empty vector when K is empty. This is the empty-prescription row
of expansion. Keep repeated classes in the product.

At date t define U(i) = max(32,P(t+9−i),P(t+10−i)) with the last
argument omitted at i = 0. Multiply each coefficient by the product
of U over its code list and sum. Add

    (max(32,P(t)) + max(32,P(t+1))) * 2^128.

Both floors matter. At endpoint one, j zero, flag false and t one,
both direct inputs are zero. Dropping the floors loses 64 times
2^72 after rounding. In the selection inequality the unfloored
direct inputs are smaller, so this increase is allowed. This
explains the floor in the stored numbers without changing the
mathematical requirement.

Round up the total divided by 2^56. The original denominator is
2^80 times 65536^4 and the output scale is 2^88. Precompute the
eleven rows once with eval%. Use the original date sequence,
including coverage 227 twice before 225. Use this branch only
at j < t < 36. Pack into the same 89-bit fields as before. Do not
substitute the grouped tariff approximation involving the maximum
of several classes, since those monomials can have different values.

Independent replay with Uniform2754WorkerThreeEarlyPrices.expansion,
Uniform2754WorkerThreeEarlyWave.coverage and FrontPrices.rows on
1db8df402 matches all 10,134 saved fields, with 144 mismatches
without the direct floors. The remaining branches and header
dictionary are unchanged. Keep the selection, validity and budget
checks. The calculation is a proposal only, with no new assumption
about the physical price or the consumer's evaluation cost.

Run `python3 -I -B docs/reduction/scripts/LaterPolynomial2752.py SRC`
where SRC contains Uniform2752RetainedDated.lean and
Uniform2752RetainedArithmetic.lean at 1db8df402. The replay prints
`10134 144` for the total and the unfloored mismatch count.
