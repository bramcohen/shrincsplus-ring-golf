# Combining the six interior walk stages at 2,752

This reduction applies to arbitrary books and cuts. It leaves the price
of the terminal stage separate and uses the refined gate everywhere.
The trial at load 6 with separate ceilings for each stage gives
218603, 13502 and 113 billionths for the three widths. These are
estimates from replacing the two ordinary ingress factors in the
Python walk, including its terminal ingress. No old walk ceiling is
assumed. The purpose of the reduction is to use a single propagated
population for all six interior prices at one width.

## A certificate with a continuation parameter

Fix a load, width and cuts. Write G for an arbitrary continuation
with natural values. Write O_b(G) for one ordinary step of the
original walk at block b, with both incoming flags as parameters.
Write J_b(G) for the first transition of stage b applied to G,
including the young encoding and the two false entry flags, divided
by 2^192 times deckUnit(b). Put T equal to the sum over the four
terminal positions with offset zero. Each position keeps its own
rounded tariff. Use the separate offset-two term at p = 0.

Take rational functionals A_b on continuations, for b = 1,…,7.
For instance, use the dot product of a nonnegative table with the
continuation divided by 2^192 times deckUnit(1). The tests are

    0 ≤ A_1(G)
    A_b(O_b(G)) + J_b(G) ≤ A_{b+1}(G)    for 1 ≤ b ≤ 6.

In the common-denominator example, multiply the young entries by
deckUnit(1)/deckUnit(b) after unpacking. Scaling an encoded entry
before reading its digits would need a separate carry argument.

## Proof

Let G_p be the ordinary suffix of length p applied to T. Then
G_{p+1} = O_{6−p}(G_p) for p from zero through five. If C_p denotes
the sum of the four unweighted tickets at p, position linearity gives
C_{p+1} = J_{6−p}(G_p). Consequently

    A_{6−p}(G_{p+1}) + C_{p+1} ≤ A_{7−p}(G_p).

Inductively the sum through p plus A_{7−p}(G_p) is at most
C_0 + A_7(T). At p = 6 drop the nonnegative residual.
The root ticket contributes zero by the first two block tests.
Multiplying by the nonnegative width weights and summing gives the
required upper comparison, with no table equality hypothesis.
Only the terminal dot and local transfer tests need numerical proofs.

## A fixed scale for intermediate tables

Take natural-valued table functionals B_b on natural continuations,
and define A_b(G) as B_b(G) divided by 2^192 times deckUnit(b).
Put U_b = advanceUnit(u,b,q,1). If I_b(G) is the young numerator,
it suffices to show

    B_b(O_b(G)) + I_b(G) ≤ U_b B_{b+1}(G).

Indeed, deckUnit(b) is U_b times deckUnit(b+1). When producing a
table, add both contributions at each target and then round up after
division by U_b. A termwise inequality suffices since the continuation
is nonnegative. This avoids a growing common denominator in the table.
At q = 6 the largest entry in the six rounds was 177 bits. The width
ceilings were 218599, 13499 and 111 billionths, giving 232208 with
one ceiling after summing the unrounded widths. Scales 2^224, 2^256
and 2^320 gave the same four ceilings. These trials are independent
of the conditional Lean statement.

## Reproduction

The [small replay](scripts/RetainForward2752.py) uses the young
encoding and terminal prices of the Walk scripts. Its ordinary
and terminal integer blocks are computed separately with the
refined gate. It exercises [the grouping](RetainWalkGroups2752.md)
and the rescaling, without establishing that the Python transfer
or fee calculations equal the Lean sources.

```sh
python3 -I -B docs/reduction/scripts/RetainForward2752.py 6 192 224 256 320
python3 -I -B docs/reduction/scripts/RetainForward2752.py 9 192 256
```

At q = 9 both runs gave 30398747, 2383077 and 19227 billionths,
or 32801050 after one joint ceiling.
