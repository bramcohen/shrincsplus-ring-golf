# Direct Ordered offers and the NativeGroup invoice

Transcribe the direct representatives in ChainPeak at d069ce81b0
in the namespace of Uniform2752ChainPeak. Let mode be Option Bool.
Use none for coarse and some m for grouped with merge m at b=j/4.
Generate pending and centered at distance zero. For each t in slots
(j+1) and each distance d in 1..4, generate these radius and mark pairs.

* Include (4,true) always. Stop here if coarse or the age is saturated.
* Also include (2,true) for d ≤ 2.
* Add (1,false) at d=1, (2,false) at d=2 and (4,false) for d>2
  except at slot zero.

Check the following finite statement with d and input radius in Fin 5
and booleans for the mark, slot zero and collapsed premium. Require
1 ≤ d. Every emitted pair is legal. Every legal pair has a representative
with the same premium when required and no greater prepaid credit.
Two emitted pairs with matching required premium have equal credit.
These are precisely the cases of the credit formula in ChainPeak.

For releases at t the key uses that exact positive time and d. Two
releases with the same key therefore have the same t and d. Their
tags match exactly when premium is collapsed or premiums agree.
The two special offers stay separate, since their times are 0 and j+1
and releases have positive distance. Thus the generated menu is a
subset of menuAt and covers every member by key at no greater charge.
Its members are cheapest, since any cheaper competitor would itself
be covered by a generated member of the same key, contradicting the
equal credit check. Conversely a cheap member has a generated
representative with equal charge by its minimality.

In Ordered.Census the target identities are

```lean
theorem direct_peak (k : Fin 3) (j s m : ℕ) (mode : Option Bool)
    (r : Group) (f : Rates → ℚ) :
    directPeak k j s m mode r f = reducedPeak k j s m (modeTag j mode) r f
theorem direct_ceiling (k : Fin 3) (j s m : ℕ) (mode : Option Bool) (r : Group) :
    directCeiling k j s m mode r = ceilingRates k j s m (modeTag j mode) r
```

The filtered quotient images agree by the two inclusions above since
menuRate depends only on time and distance. Include zero on both
sides. Rewrite the four observations and the repeated denominator,
then use ceiling_eq. Substitute under the multiset map in amount and
apply amountLe at s=36,40,44. All credit factors and support premises
remain unchanged. Additional cost 0 μG. The computation of peak
values and the eventual payment are separate from this equality.
