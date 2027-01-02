# Interleaving an ordered family (6.2.2.13)

Let K and L be finite and equally large via e₀ : K ≃ L. The date
map is g : L → Fin 4. Let P be any finite type of per-date orders.
For each correct d : K → Fin 4 fix a bijection
b d : P ≃ MatchesBy d g. In the application P is the product over i
of orders Fin (card Eᵢ) ≃ Eᵢ. Read the positions of d in increasing
order to get their ranks, apply the orders, then tag their labels
with i. Each step is invertible. Use this same convention for F.

Suppose F : (K ≃ L) → ℚ and H : P → ℚ satisfy
F (assembleBy (b d p)) = H p for every correct d and p.
Then

    (∑ e, F e) / (card K)! = (∑ p, H p) / card P.

Apply orderSum and reindex each correct inner sum by b d.
Incorrect strings contribute zero, since any matching witnesses
the fibre cardinal equalities. Thus the numerator is C times
the sum of H, where C counts correct strings. Apply the same
unnormalized result to the constant one. This gives (card K)! =
C * card P, with positive left side even for empty K. Cross
multiply. This avoids computing C or dividing by an unsupported
date count. A payoff which reads the interleaving itself still
requires the original double sum.
