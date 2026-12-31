# Carrier inverse transcription check

The proof and exact statements are in CarrierInverse2752.md at
0f9d83d38f6fae2674743013ac7864182a433ebe. Against main cee444f0a,
RollingBlock.changed adds the residual to the b field after the
entire truncated marks expression. It always stores the remaining
pooled count in d. Thus under the advance guard, substituting z
and splitting on the last-block flag recovers both indices by
natural subtraction. The only bounds needed are the second and
third conjuncts of admissible. Even without the guard, both
candidate indices lie in range. Collapse the outer sum by showing
each other inner sum vanishes. Collapse the remaining inner sum
by the same guard implication. The retained advance still tests
the guard. This proves lane_single with no validity hypothesis.

For phi_single fix the outer r. An equality r+s=l with s≤d
implies r≤l and l−r≤d. Without this conjunction every summand
vanishes. With it, l−r is in range and every other s fails the
equality. Both statements preserve the original rational factors
without positivity assumptions. No cost or reach change is claimed.
