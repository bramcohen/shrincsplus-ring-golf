# A common integer denominator for contact bills (W19.81)

At cae8a714ff, the two Alias29CostLiteral bounds, the two
Alias29AdaptivePrices intervals and the Alias29AdaptiveH bound
can all use the same arithmetic reduction. Preserve the five
statements and their bounds.

Let P k j be pooled k j and b = 200 for a common bill, or
upper tightH k j and b = 160 for the tight-H bill. Put
J k = tickets k. Unfolding Distinct.Reweighted.slots gives
unitCap k = scale * J k / (29 * Zm). Write V k i for the
selected literal column and f = 82 for adaptive direct,
or f = 1 for the other modes. The q-th width power, where
q = i.val+1, is 2^((4+k.val)*q). Its exponent E is at
most 6*28 = 168. The price term is therefore

    scale * (npos k * J k * P k q * V k i) /
      (29 * Zm * f * 2^(b+192+E)).

Define M to be the natural sum over Fin 3 and Fin 28 of

    npos k * J k * P k q * V k i * 2^(168-E).

Then the bill is scale * (M : ℚ) / (29 * Zm * f * 2^(b+192+168)).
To prove the equation, establish the width power by mul_pow,
pow_mul and 16 = 2^4. Use E + (168-E) = 168 from the Fin
bounds, and pow_add. Rewrite the dyadic denominators using
this power identity and the nonzero constant factors. This
makes the terms share the denominator. Pull the constants out
of both sums and push the natural casts through products and
sums. The same lemma takes both source mass functions. Prove
the three slot constants once by fin_cases and kernel decision.

For kernel checks, define M over List.range 3 and List.range 28
and connect the list sum to the Finset sum via List.toFinset_range
and sum_fin_eq_sum_range. Rewrite by the bill equation once,
then clear the positive denominator with div_le_iff₀ and
le_div_iff₀. Scale is a fixed rational, so expose its numerator
and denominator once. This leaves natural inequalities and skips
the intermediate rational reductions at all 84 terms. The H
case still computes its 84 endpoint maxima. No change to pointwise
price definitions is needed.

The Python pilot reconstructs the five source bills independently
as sums of fractions, then checks exact equality with the aligned
integer sums and all seven stated inequality directions. The aligned
numerators are 456–496 bits. Reserve 5,000 source bytes and zero CPU
credit until paired Lean timings. The H and common paths can be
measured separately. Apply only to bills retained after route cuts.
