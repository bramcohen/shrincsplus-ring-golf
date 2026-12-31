# Normalization for Arrival.law_bound (6.2.2.13)

Use Scale K and i < K.arrivals. At U=K.u and D=K.den the
two rational equations needed to substitute the weight rows are

    (compulsoryPrice K P c i : ℚ) / D =
      ∏ j : Fin i, net (P/U : ℚ) c j.val
    (extraPrice K P c i p : ℚ) / D =
      net (p/U : ℚ) c 0 / (2*K.b*(i+1) : ℚ) *
        tail (n := i) (P/U : ℚ) c.

Divisions on the right are rational. For one factor,
net (P/U) c j equals the cast of P ∸ (c+j)*U divided by U.
Split on whether the deduction is at most P, and clear the
positive denominator. For either offset d, multiplying the
first n net factors starting at d gives fall P c U d n divided
by U^n. Induct by splitting the last Fin index. For the tail
use a modified factor equal to 1 at zero. Its product over all
i+1 indices equals the original product over the nonzero indices
and splitting its first term yields the offset-one product.
This argument works even if the zeroth price is zero. Apply the
cross-multiplied identities of JointWeightScale and clear the
positive denominators. Replacing factors on the right-hand
sides of Arrival.compulsory and Arrival.law_bound now preserves
their exact inequalities for any nonnegative weight function.
