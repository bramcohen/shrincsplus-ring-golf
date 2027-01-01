# M13 tailExact handoff at f5232030e8

Replace the uniform divisor paragraph in the carbon-2 M13–M16 handoff
by the following lemma and instantiation. All numbers exact by unfolding
and integer arithmetic. The decimal mass check is multiplication by 14!.

For any TailIn T assume one of the following bounds.

    T.before ≤ 33 ∧ T.k = 29
    T.before ≤ 18 ∧ T.k = 7
    T.before ≤ 12 ∧ T.k = 4

Then tailExact coreK T = true, with no condition on T.force, T.support,
exit caps, incoming rates or selected book. To instantiate for buildTailIn,
split b = 0, b = 1 and the remainder and reduce Boundary.centers and
bookBefore. opTailIn just substitutes its decoded force.

Unfold tailExact and apply List.all_eq_true twice. Use List.mem_range
to obtain c < min (T.before+1) 29 and m < ms. Put f = if T.force ≠ 0
then 1 else 0. Splitting support and force yields m+f ≤ 14, including
ms = 1. It suffices to prove the modulus equality even in the skipped
branch. With truncated subtraction put

    e = c+m+f+(c-T.k)
    d = 4*e + 17*m.

The three alternatives give e ≤ 42,43,34 respectively by omega, so
d ≤ 410. Rewrite 16 as 2^4 and 2*coreK.b*coreK.u as 2^17.
Using pow_mul backwards, pow_add backwards and commutativity the divisor
is 2^d * fact m. The mass is 2^416 * fact 14 by closed arithmetic.
Use pow_dvd_pow and fact m ∣ fact 14 (induct the upper argument using
the defining successor equation), then mul_dvd_mul and Nat.mod_eq_zero_of_dvd.
This proves both Boolean loops without enumerating bands.

The extra factor 16^28 in the proposed universal divisor double counts
the excess above the center. At c = 28 the only applicable center here
is 29. The actual maximum e = 43 occurs at c = 18, k = 7, m = 14,
f = 0 with nonempty support. This repairs the divisibility input to M13
and leaves the M14–M16 consumer interfaces unchanged. It gives neither
core success nor a physical row comparison nor L.3.4.1.
