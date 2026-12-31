# Padding law (extraction)

For a fixed block token u take D ⊆ Fin 4 consisting exactly
of days when its label is centered. Write b : D → Bool for
turn disagreement at each of these dates. Then

    avg (fun w : Fin 16 => if Padded u w then 1 else 0)
      = (1:ℚ) / 2^D.card.

The testBit map Fin 16 → (Fin 4 → Bool) is a bijection by
GuardMask.bits and its four coordinate identities. Padded is
equivalent to restriction of this vector to D giving b. Apply
avg_transport and avg_restrict along the subtype embedding.
Only b contributes to the remaining finite sum, and its
denominator is the number of Boolean functions on D.

By avg_factors this holds simultaneously for any finite family
of tokens, giving a product of the reciprocal powers. The
power counts exactly the center turns. It does not include
the separate fair bit leading into the first center, which
is charged at the extra or compulsory contact. JointPhysicalRank
makes the output mask and survivor tests constant on the
support of this padding law. Thus one can sum padded outcomes
with their exact physical probabilities, without imposing a
factor of 1/16 for each individual physical history.
