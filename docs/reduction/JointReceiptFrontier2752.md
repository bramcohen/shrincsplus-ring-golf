# Joint pricing without double counting

This generalizes ColumnBudgetSwap2752 to a variable heavy bill.
Keep the same 84 cells with mean bound 28080 and fee bound 9625,
including the fee offset. Keep the diagonal and all physical and
reader hypotheses. Use T = 2^20, ρ = 5713/4002 and define

    P = (5713/4379) * (2786815191/10^6)
    b = (108586245/10^6) * 4002/4379
    x = b + 92 + 2/10^10.

Let D ≥ 0 bound the deep part of the high bill in ticks. D may be
rational. Let U = F+J+L bound the three small-deep terms in μG,
excluding the fixed 0.123 and 9.199. Under the same scalar interfaces
as ColumnBudgetSwap2752 the following two conditions suffice together.

    D ≤ 644188467
    D + T U ≤ 5584610697

Indeed take dd = ρ(x + D/T) and a = 21150 - dd. The first right
side is floor(T (1150/ρ - x)), hence dd ≤ 1150. DuoPrice2752 and
large_rows give hh. For the second condition use

    5584610697 = floor(T ((11525-P)/ρ - x - 9.322)).

The low proof yields M ≤ P + ρ(U + 9.322). Thus M + dd ≤ 11525.
Consequently 9625 + M ≤ a and 28080 + M ≤ 39605 < 40000 since
dd ≥ 0. These are exactly the fee and mean requirements, respectively.
The total remains 21150. This uses the receipt theorem directly and
does not assert that the previous fixed internal caps still hold.

## Example combinations for the size plan

Use the unrestricted keepAll accounting from g6r7 in #629 comment
8296013112, with the caps of Uniform2752LargePort.Arithmetic.
The first bill includes its spill and the middle bill adds its spill
once. Assume their combined amount is at most λ times
388974387 + 9256927 + 21242 = 398252556. The complement is empty.
Use D = 5284316 + 114961936 + λ * 398252556. At F = 1250 and
J = 4271/2 the following simultaneous caps on L suffice, rounded
down to tenths.

| λ | D in ticks | L in μG |
|---:|---:|---:|
| 1 | 518498808 | 1445.9 |
| 17/16 | 2173558371/4 | 1422.1 |
| 9/8 | 1136560755/2 | 1398.4 |
| 19/16 | 2372684649/4 | 1374.7 |
| 5/4 | 618061947 | 1350.9 |
| 21/16 | 2571810927/4 | 1327.2 |

The script in ColumnBudgetSwap2752 checks both inequalities with
exact fractions. The table allows a pilot to pick one joint point.
Adding the extra late allowance from the first row to the last
row would spend the same margin twice. Neither the new physical
suppliers nor savings are inferred. This only prices combinations
at the same outer bound and adds constant arithmetic to the adapter.
