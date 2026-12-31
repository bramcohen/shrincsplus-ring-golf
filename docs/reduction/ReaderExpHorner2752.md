# Exact Horner evaluation of the exponential certificate (W19.80)

At cae8a714ff, RootCountExp defines expsum X by a fold over 90 terms.
Alias29Weights.checked evaluates it at 54 concrete inputs. A descending
recurrence computes the same natural number with no factorial division
and two multiplications per index.

Put Q = 2^80 and m = 89. At position k ≤ m the two state entries are

    C_k = (m! / k!) Q^(m-k)
    A_k = ∑ j ∈ [k,m], C_j X^(j-k).

Begin at k = m with C_m = A_m = 1. For k > 0 update to k-1 by

    C' = C_k * k * Q
    A' = X * A_k + C'.

Since k! divides m!, write m! = d*k!. Then
m! = d*k*(k-1)! by the factorial recursion. Cancel the positive
factorial to identify both natural quotients exactly. Also
m-(k-1) = m-k+1. These facts identify C' with C_(k-1).
For the second entry split the sum on [k-1,m] into its first term
and the sum on [k,m]. In the latter, rewrite
j-(k-1) = j-k+1 and distribute X. The first term is C' since
the power is zero. This proves the state invariant.
At k = 0 the sum is the defining fold of expsum. Use the
fold-to-finset sum lemma from expsum_le or extract it for reuse.

A possible Lean statement is

    theorem expsumHorner_eq (X : Nat) : expsumHorner X = expsum X

where expsumHorner projects the second component of a descent
initialized at (1,1). Define descent structurally on k, with zero
returning its input pair and successor updating with k+1 before
calling descent at k. The induction should generalize the input
pair and carry both invariant equations. Alias29Weights.checked can
rewrite its expsum occurrences with this equality before decide +kernel.
Alias29Mass can continue to use expsum_le through its original statement.

The pilot checks equality at all 54 source inputs, plus 0, 1 and Q,
at degrees 0, 1, 2 and 89. Python timings across the 54 degree-89
inputs were about 67 ms for the direct sum and 4 ms for the recurrence.
This measures arithmetic only. Record zero CPU credit until a paired
Lean build and replay measure the effect. Reserve 4,000 bytes for the
recurrence, proof and call site. No μG change. Only take this trade if
the load route retains the certificate.
