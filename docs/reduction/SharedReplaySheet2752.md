# Shared replay prices in the installed 15-level sheet

Fix the current paid level `j`. Write `V = nextValAt quotes15 j`,
`T = priceQ 154`, and `Z = widthPrice`. All three are the rational
entries of the installed sheet. Its terminal-level convention for `V`
is 1 when no level remains. Use the owner multipliers
`a = ownerCoeffA0Q` and `f = ownerCoeffF0Q` from the fresh calculation.
Let `A_k = stageA k` and `F_k = stageF k` for HT stages `k = 1,2`.

For a given owner width price `z`, the remaining backward prices are:

| Stratum | Slope | Offset |
| --- | --- | --- |
| 0 | `L = a T + f V` | `0` |
| 1 | `A_1 L` | `F_1 V` |
| 2 | `A_2 (A_1 L)` | `A_2 (F_1 V) + F_2 V` |

Write their real casts as `sharedSlope j s` and `sharedOffset j s`.
Every entry of this table is nonnegative. The constants `a,f,A_1,A_2,
F_1,F_2` are fixed nonnegative rationals, `T` is a nonnegative
`powerQ`, and `V` is either 1 or a nonnegative integer quote divided
by one million.

At the mean `z = Z`, the three prices are exactly
`y0At 154 V`, `y1At 154 V`, and `y2At 154 V`. In stratum 0 this is
`stageA_zero_eq` and `stageF_zero_eq` followed by distribution of
`Z`. The succeeding rows apply the map `y ↦ A_k y + F_k V` to the
previous row. This is also the backward chain over the remaining
HT stages, in descending order, then Owner. For a uniform
per-stratum allowance use `z_max = (6/5) Z` everywhere and
`z_bar = Z`. Each width-specific dyadic price is at most `z_max`
by `max_widthPrice_le_six_fifths`. Nonnegative slopes preserve this
bound. The terminal price is still `T`.

## Prefix and mass comparison

Define `P_0 = H_1 H_2 H_3`, `P_1 = H_2 H_3`, and
`P_2 = H_3` using `H_k = hardPrice k`. In order, the corresponding
block counts are 1,870,411, 2,210,765 and 2,100,739. Each is below
`2^33`, so `blockRate_pow_le_priceQ` bounds the real price of that
block count by the real cast of `H_k`. The exact product identity
`sharedPrefixPrice_eq_prod` and nonnegative factors then give
`sharedPrefixPrice s ≤ (P_s : ℝ)` at every stratum. This uses
factorwise rounding, which is the rounding used in `repeatsAt`.

For each `s : Fin 3`, `mStrat s.val = sharedMass s` as rationals.
The stratum-zero identity puts the product of two ratios over the
common denominator `2160 * 4992 * 512`. Stratum one combines the
two divisions over `2160 * 512`. The last branches are identical.
The mass factors are nonnegative.

## Exact scalar interface

These facts prove the missing `hb` of `shared_at_live_cut`:

```lean
theorem sheet15Flow_shared_bound (j : Level) :
    (rate15 : ℝ) * (acceptance : ℝ) * ((6 * (j.val : ℝ) / 5) *
      ∑ s : Fin 3, (mStrat s.val : ℝ) *
        (sharedSlope j s * (widthPrice : ℝ) + sharedOffset j s) *
        sharedPrefixPrice s) ≤ sheet15Flow.shared j
```

Compare each summand using the prefix inequality and the
nonnegative product of mass and mean tail price. All outer factors
are nonnegative. Replace the mean tail prices by the corresponding
`y0At`, `y1At`, `y2At`, and expand the three-term sum. Associativity
identifies it with the real cast of `repeatsAt 154 V`.
Finally `acceptance_eq_accept2752` fixes the acceptance factor, and
`priceQ 0 = 1` follows from the zero branch of `powerNat`. The
remaining expression is exactly the cast of `sharedAt 154 0 quotes15 j`,
which defines `sheet15Flow.shared j`. The factor `6/5` appears once,
in the comparison handled by `shared_of_unread`; the scalar inequality
uses mean prices in its sum.

The per-stratum conditional bound still needs concrete stage inputs
for `hshared_s_prefix_price`. The scalar inequality applies at every
level independently of those inputs.
