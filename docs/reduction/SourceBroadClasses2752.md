# Broad Walk ranks by three demand classes

This is an exact partial reduction of the Walk side of the 95
comparisons. It applies before the terminal stage. Keep n≤5 on the
existing masked calculation, where the output bit affects prices.
For n>5 there is no need for a loop over the eight demands for every
tag, mode and output bit. The following identity also applies in
the presence of positions disabled by starts.

## Three products for the full set of tags

Fix u,b,e,l with n=e+l>5. Let J mark survivors. At the open tuple
of PairLite.freeAt write R for the book radix and C for center. For
each v=false,true write X for low and Y for high from calcTerm.
Let p,q,r,s be the four reserve factors when their bit is true.
They equal zero for a disabled slot. In particular the formula
does not implicitly enable early slots at stage one. Define

    D(x,n,j) = (n falling j) x^(n−j)

with value zero for j>n. Use the following five numbers separately
for each v, either as polynomials in J or evaluated at the word radix.

    L0 = 4 X^e
    L1 = 2 q D(X,e,2)
    L2 = p (2 D(X,e,2) + q D(X,e,4))
    H0 = 4 Y^l
    H1 = 2 (r+s) D(Y,l,2) + r s D(Y,l,4)

For class a=0,1,2 let P_a be the following value at v=false and
T_a its value at v=true.

    class 0     R L0 H0
    class 1     R (L0 H1 + L1 (H0+H1))
    class 2     R L2 (H0+H1)

These are the empty demand, nonempty demand without the first bit,
and demand containing the first bit, respectively. Indeed an unset
slot contributes 2. With first bit absent the two low choices are
00 and 01, giving L0 and L1. With first bit present they are 10
and 11, giving L2. The high nonempty choices 10,01,11 give H1.
The two entrants for each bit must be distinct across reservations
in the same half, hence D(X,e,4), not the square of a second
derivative. These products account for all masks disjointly.

For incoming i, seen bit g, outgoing h, put a=1+i. For all three
actual modes (i,g)=(0,0),(0,1),(1,1), the four entries of
`RetainPacked2752.matrix true u b e l i g h` in tag order are

    [8 T₀ δ, 4 (P₀−T₀) δ, P_a−T_a, 2 T_a],
    δ = [i=0 and (g or h)].

All entries acquire the same factor C^k for k initial followers.
The only disabled gate for a nonempty demand would be i=1 with
g=h=0 and no other set bit. This cannot occur in these three modes.
For arbitrary bits handle that case by using R L2 H1 plus
R p q D(X,e,4) H0 for class 2. This removes precisely 1000.
For the differences, every T term is coefficientwise bounded by its
P term by inspection of the offers at both v. Thus subtraction
commutes with grouping and no negative natural digit is used.
The tag reset at full survival must still be performed.

Consequently at a fixed panel the empty two tags use ordinary
incoming-zero mass plus fresh mass only when h=1. The last two
tags use class 1 on ordinary incoming-zero plus fresh, and class 2
on ordinary incoming-one. Those two results are common to both h.
This is six channels including both empty-tag choices, versus 24
before linear combination. It is invalid to share incoming flags
for the next step without also propagating the empty tags correctly.

## Derivative form without an entrant loop in the rank

Take a fixed old age-one count and tag, and a fixed residual age
and tag. Write F₀,F₁,F* for polynomials in K,E,L whose coefficients
are incoming mass after the admission g(e,l), including the stage
multiplier D_b^(q−e−l) (16R)^(q−k−e−l). Use ordinary incoming
zero, ordinary incoming one, and fresh, respectively. Keep just the
broad terms. Assign residual counts before forming these polynomials
by min(y,q−x−k−e−l), resetting the residual tag at zero.

Let Z mark the new active count c=k+e+l and let ∂E² and ∂L² mean
second formal derivatives. Define operators

    A = (2 + q Z² ∂E²)
    B = (2 + r Z² ∂L²)(2 + s Z² ∂L²)

where q in A is the second reserve factor. Before substitution form

    N = R ( B A (2(F₀+F*) + p Z² ∂E² F₁) − 16(F₀+F*) )
    O_h = 16 R (F₀ + [h] F*).

Evaluate at K=Z C, E=Z X, L=Z Y for each of the two v. The coefficients
of Z^c J^j of N give the combined nonempty P,T and those of O_h give
the combined empty P,T. Apply the tag formula above. The proof is by
linearity on K^k E^e L^l. Each second derivative produces exactly one
falling pair and the extra Z² restores the total degree. The 16
removed is the empty product of four unset positions. Thus no
derivative acts on prices, nor on the guard for n>5. Over naturals
use the disjoint positive expression for N instead of polynomial
subtraction. This identity is for the unrounded transition, so it
does not permute any rounding steps.

## Audit and estimated cost

[SourceBroadClasses2752.py](scripts/SourceBroadClasses2752.py) compares
all 26496 packed polynomials for k=0, the four stage kinds, e+l=6…28,
both incoming and outgoing bits and all four tags against the
independent SixRank.group with seen=true. The extension to k>0
multiplies by the common center power. The SHA256 of the byte stream
is 6c8ca425de011c22d1f3afd3593b1954ad843bcc0dfe5f11921ecdba6aa84e90.

The scalar class formula needs 1656 sets of six packed numbers
across the four kinds and 414 entrant splits. At an assumed
0.1–1 ms per number, construction is around 1–10 seconds, excluding
proofs, sharing and application. Estimate 15–35 kB of source for
the class identities, another 25–55 kB for the derivative version.
The six channels alone do not suffice for the time target. To bound
a dense application count, sum over q=6,…,28, 0≤x≤q−6 and
6≤c≤q−x. The number of (age-one tag, residual, residual tag)
choices is (1+3[x>0])(1+4(q−x−c)). This sums to 186484 per
stage and width. Multiplying by c+1 before summation gives 2072484
survivor digits per channel. Even just six channels at six stages
and three widths give a dense layout of 223828272 digits, before
the narrow part, masks at seven or prices. At the unrelated 332108
packed comparison lanes/s in SourceLean that digit count corresponds
to 674 seconds. This is a scale indicator only. The derivative
substitution still requires an inexpensive way to form its input
and to do the substitution. No full-budget conclusion follows.
