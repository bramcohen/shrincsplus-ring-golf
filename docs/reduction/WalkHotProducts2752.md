# All hot responses from four double products

Fix q,c, a front group and s in
[WalkBill](scripts/Uniform2754WorkerThreeWalkBill2752.cpp).
Use n=q−c. After the cap at one of SourceHotCap2752 at 16e20263b,
the hot sum has this input for each p+D≤n and v=0,1.

    Fᵥ(p,D) = fee[p][v][D][n−p−D].

Set forbidden entries to zero, including p>25, D below the
minimum degree and v=1,p=0. The same proof applies with these
entries already carrying their original inner tariff ceilings.
The following transform evaluates **all** hot ages and tags
for that group and s, with no additional μG cost.

## Coefficient identity

Write x for the hot age, i for its admissions, h for its other
choices, δ=i+h, l=x−δ. The ordinary hot polynomial is
R^x with R=1+2(U+V). Its coefficient at U^i V^h is

    B = x! 2^δ / (i! h! l!).

Tag 1 permits one replacement by T=1+4(U+V). Tag 3 permits
one eight. Tag 2 permits both, subject to the available count.
The eight contributes S=1+8V when quiet and 8U in the loud
difference. The two maxima are taken separately as in makeHot.
For x>0 put z=max(0,3h−i). The quiet and loud coefficients,
each divided by B, are

| tag | quiet | loud |
|---|---|---|
| 0 | 1 | 0 |
| 1 | 1+δ/x | 0 |
| 3 | 1+z/x | 4i/x |
| 2, x≥2 | 1+δ/x + z(x+δ−2)/(x(x−1)) | 4i(x+δ−2)/(x(x−1)) |

To prove this, T dominates R in each coefficient, so always
use T when available without displacing the eight. The increase
T−R gives δ/x when multiplied by R^(x−1) and divided by B.
To compare including the quiet eight with omitting it, use
S−R=6V−2U. Against R^(x−1) this gives (3h−i)/x. Against
T R^(x−2) both the U and V terms acquire the same multiplier
1+(δ−1)/(x−1), by the tag-one calculation on degree δ−1.
For δ=0 both terms vanish. This proves the stated positive
parts. For the loud difference one must include the eight for
a nonzero coefficient. Multiplying 8U by the same two possible
products proves the last column. At x=1 and tag 2 the quiet
maximum is 1+4U+8V and the loud one 8U, since both replacements
cannot be used at once. At x=0 only tag 0 is used.

## The four kernels

For output u,a with u+a≤n let x=n−u−a. The two reads at
p=u+i,D=a+h are Q=F_{min(1,i)} and
L=F_{min(1,max(0,i−1))}. Define

    W = z Q + 4i L
    V = (Q, δ Q, W, max(0,δ−1) W).

Sum V with multiplier 2^δ/(i!h!l!) over i+h≤x. Call the
four resulting numbers A,B₁,C,D₁. Then the output is

    tag 0    x! A
    tag 1    x! A + (x−1)! B₁
    tag 3    x! A + (x−1)! C
    tag 2    x! A + (x−1)! (B₁+C) + (x−2)! D₁.

This follows from the table by expanding x+δ−2=(x−1)+(δ−1).
For tag 2 at x=1 use the explicit exception

    F₀(u,a) + 4 F₁(u+1,a) + 8 F₀(u,a+1) + 8 F₀(u+1,a).

## Integer evaluation

Let H=n!. For each v form the polynomial in two variables
with coefficient H Fᵥ(p,D)/(n−p−D)! at (n−p,n−D).
For each of four coordinates r form two more polynomials
with coefficients at (i,h)

    H 2^δ / (i!h!) times the coefficient of Fᵥ in Vᵣ.

These are integers since i+h≤n. Sum the two products over v
for each r. Read the four words at (n−u,n−a). This forces
p=u+i, D=a+h and n−p−D=x−i−h=l. Hence the digits are exactly
H² times the four sums above. Apply the tag multipliers before
division by H². The division is exact by the coefficient identity.
There are at most eight polynomial products, independent of x
and of the number of u,a pairs. Each second operand depends only
on n, the coordinate and v.

For packing use stride 2n+1 for the second variable. No first
exponent in a product exceeds 2n. Use a binary radix strictly
above the largest sum of the two products evaluated at ones,
over the four coordinates. This suffices even for unread digits.
For a shorter second operand in the v=0 lane observe that only
i=0 or i=1 contributes. Exchanging the two strides makes each
such operand at most two rows long. An implementation using
rectangular products must still check total time and storage.

## Verification

    python3 -I -B docs/reduction/scripts/WalkHotProducts2752.py

The driver compares all 16675 outputs over n=0..28 to
[WalkFees.hot](scripts/Uniform2754WorkerThreeWalkFees.py)
on deterministic 256-bit test tariffs, setting the unsupported
late lane at p=0 and all p>25 to zero. The output digest
over the indexed responses is
`70e22f4c652a02e168e4fa8d187df4d7a62e834626563ff8c48c996654dcbbb0`.
The identity holds for arbitrary admissible natural inputs.
This test supplies no claim of meeting the full kernel budget.
