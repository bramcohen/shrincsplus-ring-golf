# Saturated direct prices by two packed operations

This applies to the grouped contraction of
[GroupedPair §4](Uniform2754WorkerThreeGroupedPair2752.md)
at its original scales, including every original fee ceiling.
Write t(c,i) for its upward terminal ticks, extended by zero
outside 0≤i≤q−c. For cutoff J≥1 let

    κ(i) = min(i,J)
    τ(c,i) = t(c,i) for i<J
    τ(c,J) = max {t(c,l) | J≤l≤q−c}, defaulting to 0.

In particular t(c,i)≤τ(c,κ(i)). There is no monotonicity
assumption on price digits. A zero before a positive price
causes no difficulty.

## Packed nonnegative inputs

Fold every coefficient at index i to index κ(i), by addition.
For a polynomial A denote this operation by S(A). Then

    S(A B) = S(S(A) S(B))

since κ(i+j)=κ(κ(i)+κ(j)). Let X=2^w and require each
nonnegative polynomial evaluated at one to be strictly below
X−1. Its folded evaluation at X is obtained with one remainder

    S(A)(X) = A(X) mod (X^J · (X−1)).

Indeed all X^i for i≥J have the same residue as X^J, and
S(A)(X)≤A(1) X^J < X^J(X−1). This last strict inequality
matters. If A=(X−1)Z^J the residue is zero instead. Here Z
is the formal variable. In checking a single convolution it
is enough to check the total mass bound on its output and
check its inputs separately. The identity avoids unpacking
the low digits and separately tracking a tail sum. Applied
after every multiplication, it bounds word length by (J+1)w
apart from intermediates.

This folding is **after** the original fee ceilings. For
example, two half units in the tail cost two after separate
ceilings and only one after a joint ceiling. It also applies
to the positive product bound with independent bias of
[DirectFactorFees](DirectFactorFees2752.md) at its larger stride.
In that case each bias digit contributes its original multiplicity
when folded, even above J. There is no use of an overlap
subtraction on already folded degrees.

## Reversed price action

For a column v on 0..J define

    R(v) = ∑_{i=0}^J v_i X^(J−i)
    P(v) = X^J R(v) + v_J · (X^J−1)/(X−1).

The latter is the reversed column extended constantly through
2J. The action of a folded polynomial A with coefficients a_t
is (A⋆v)_i=∑_{t=0}^J a_t v_{κ(i+t)}. In packed words,

    R(A⋆v) = floor(A(X) P(v) / X^J) mod X^(J+1).

Read digit 2J−i of the product. Each contributing digit of P
is at 2J−(i+t), in range, and equals v_{κ(i+t)}. All digits
including those outside the window are bounded by
A(1) max v_i, so it suffices to check that product is below X.
For an adjoint argument already reversed, extension needs only
the low digit v_J. Composing actions agrees with multiplication
followed by folding, by the same κ identity.

## Application

In GroupedPair form U* and F* in the folded ring. Replace Dᵥ*
by the reversed vector

    R(∑_c d(v,c) 8^c [ S((8+8Z)^(h−c)) ⋆ τ(c,·) ]).

Take digit J of the product of S(U* F*) and this reversed
word. This is precisely the dot product. Each original triple
of exponents contributing to the unsaturated price now reads
τ at its summed, clipped index. Thus this digit calculation
dominates the former one before any outer shifts. The same
formula holds for the two coarse rear choices separately.
Linearity permits placing the rear side of the factored fee
inside the action.

For the original grouped replay w=512 suffices. Folding
preserves evaluation at one. A reversed column has maximum
entry bounded by the original sum estimate for D, using at
most 2^75 per input tick and at most seven c summands,
16 rear masks and 2^33 per last lane. Hence the bound is
2^119·16^h or smaller. Use the same U,F bounds as GroupedPair
and the same digit estimates including the 15 front masks.
The single reversed action and final product only require
a maximum entry of the column, since each product digit
has at most one column entry per forward coefficient.

## Integer cost

Use q=22 with the C=7 [open prefix](DirectZeroLate2752.md).
The original upper ceiling here is 87258352 millionths of a μG.
The driver evaluates the clipped terminal table in the original
full-degree contraction, with cached books, columns and fees.
It checks the numerical effect, leaving packed implementation
and its timing for separate verification.

| J | millionths of a μG | extra billionths, rounded up before addition |
|---:|---:|---:|
| 8 | 87295229 | 36877501 |
| 9 | 87263407 | 5054724 |
| 10 | 87258601 | 248849 |

    python3 -I -B docs/reduction/scripts/DirectCapPrice2752.py

SHA-256 of the three result lines with LF is
`f4405e1c08b224e1759e22fa61950a9f0eaf2c5d4d780ec48009dc709404a0de`.

A machine-cost probe can iterate x ↦ x (F+i) mod (X^J (X−1))
with J=9, w=512, F near half the modulus and i decreasing by
one. Check the final residue against an independently computed
constant. This tests the size of the integer operations only.
It does not model the proof, table lookup or input construction.
