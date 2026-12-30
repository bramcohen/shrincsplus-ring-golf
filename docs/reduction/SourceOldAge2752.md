# Three positive univariate rows for Walk admissions

This extends the young starting-state Horner calculation in
[WalkBill](Uniform2754WorkerThreeWalkBill2752.md) to arbitrary
ordinary modes and tags. It avoids enumerating every entrant split
for every old age. It applies to blocks one through six. It also
applies to the admission part alone at block seven, where the cold
price may still depend on the old age, so summing it away there
without preserving that dependence would be incorrect.

## Factorization before the rank

Fix q,k,x,tx, mode, y,ty. Write M=q−k−x, d=M−y. Assume 0≤y≤M,
0≤z≤d and zero tags at empty ages. Let w(z,t) be the mass at
z,tz=t. Use E,H for early and late, S=E+H, B=1+vS, F=1+NS,
where v=D/2048 and N are the block's age and spare rates.
The nonunit badge lists for tag 0,1,2,3 are (), (2), (4,2), (4),
truncated to the age. On the z list take A to be the multiset of
v(r−1) for its badges r. Define c₀=1, c₁=sum A and c₂=the product
of both entries if present, zero otherwise. For a=0,1,2 run

    T_a(−1) = 0
    T_a(z) = F T_a(z−1) + [a≤z] B^(z−a) sum_t w(z,t)c_a(z,t).

Indeed the z factor for badge r equals B+v(r−1)E. Taking the E
correction at exactly a positions gives c_a E^a B^(z−a). Ordinary
positions admit no correction. Induction on z gives the spare
power F^(d−z) for mass inserted at z when read at d. Hence the
oldest factors sum to T₀(d)+E T₁(d)+E² T₂(d). In particular tag 2
at z=1 has c₁=3v and c₂=0, while at z≥2 it has c₁=4v and c₂=3v².

Let f and h indicate whether 4 and 2 occur in the y list.
The remaining age factor is separable. Set

    P_a(S) = T_a(d) (1+4vS)^f
    Q(H)   = (1+vH)^(y−f−h) (1+2vH)^h.

The desired admission polynomial is exactly sum_a E^a P_a(S) Q(H).
Thus only three univariate Horner rows are required. For each
a≤min(2,d), i≤d−a+f, j≤y−f, let n=a+i+j and put

    V = [S^i]P_a · [H^j]Q
    R*(a,i,j) = sum_{u=0}^i choose(i,u) R(a+u,j+i−u).

Here R(e,l) is any original linear rank column for this k, mode
and block, including all narrow-mask or broad rules. It can itself
be a packed survivor word. Use V times R* and the usual common
multiplier for n. This follows by expanding S^i. The rank transform
is independent of all three ages and can be shared across loads
at fixed k, book and mode for a fixed word radix. It has the
addition-only recurrence

    R*(a,i+1,j) = R*(a,i,j+1) + R*(a+1,i,j).

The right side can require a>2 internally. Alternatively produce
each of the three sequences at fixed n from successive adjacent
sums on the source vector R(e,n−e), retaining only the first three
entries of each shorter vector. No transform across a change of
n is valid. Rank digit extraction, tag reset and rounding follow
the sum, as in the exact natural recurrence.

## Combining residual ages

Each term above leaves r=min(y,M−n) with residual tag ty unless
r=0, then zero. This condition is independent of u. For fixed
a,i,j and ty, pack V from all y with radix L and exponent y. Take
V=0 for illegal inputs. Choose L greater than the sum of V over
y and tags, for instance two plus the sum of input masses over
y,z and tags times (1+8v)^M, using N≤v. Evaluate the admission
identity at E=H=1 to see this bound, since 2^i≥1.
For code A and m=M−n compute

    A mod L^m + ((floor(A/L^m)) mod (L−1)) L^m.

The upper digits sum to strictly less than L−1. The displayed residue then gives their exact sum since L≡1 mod
L−1. Low digits are unchanged. At m=0 also sum the tag words.
This replaces per-state clipping by one shift and two remainders
at a power of two L. To multiply by a survivor column, increase
the radix to exceed the product sum at one, give survivor digits
stride m+1 and add products at equal n before extraction. This
uses no monotonicity assumption on the destination valuation.

## Audit and costs before Lean

[SourceOldAge2752.py](scripts/SourceOldAge2752.py) compares the
expanded rows with the independent refined evaluator from WalkExact
for M=1,…,9, all widths, blocks 1,…,7 and all legal y,z and tags.
The 48069 input profiles use synthetic mass and check every clipped
coefficient. The digest of the sorted tables is
d5e479e5dbda9c018ffac5810cfa8665c9c40e2575e0476306b3abd7ab2defb8.

For the dense count take q=6,…,28, k+x≤q, y≤M, and multiplicity
(1+3[x>0])(1+3[y>0]). Counting (1+4d) choose(M+2,2) per such
index gives 1472118450 original admission cells per mode, width
and stage. The Horner inputs have 10481514 mass entries. The
univariate P arrays have 8163988 coefficient positions, summing
d−a+f+1 over legal a. The separated products number 45401954 by
summing (d−a+f+1)(y−f+1). A packed implementation must
avoid evaluating these products one at a time. At 332108 packed
comparison lanes per second even the 10481514 inputs alone would
correspond to 32 seconds per mode per width per stage. This proxy
does not establish the 30 minute target. Estimate 20–45 kB for
the row identity, rank transpose and clip, before the evaluator.

## Bridge to RetainPacked2752.blockMass

Fix w,u,b,q,E,H and write d=q−w.k−w.x−w.y, a=den u b /4096,
v=2a, F=1+num u b (E+H), B=1+v(E+H). Write Y for the unchanged
age-two palette in blockMass. For each z change only w.z and w.tz.
For weights w₀,w₁,w₂,w₃ on the four tags define G(z) as the sum
of the four weighted blockMass values, using only tag zero at z=0.
Then for any family of weights indexed by z,

    sum_{z≤d} G(z) = Y · (oldest B v F weights d).read E.

Indeed trim at age two is independent of the replaced fields.
The three possible age-three linear forms are B, B+vE and B+3vE
by enter at slots zero and two. At z=0 the ordinary palette is
one. At z=1 the four palette values are B, B+vE, B+3vE, B+3vE.
At z=j+2 they are B^(j+2), B^(j+1)(B+vE),
B^j(B+vE)(B+3vE), B^(j+1)(B+3vE). In the last case trim changes
the apparent factor B+vE into B. Hence G(z) is Y F^(d−z) times
explicitAge at z. Summing and using the Horner invariant proves
the formula. This is an evaluation identity for common E,H.
The individual incoming radices depend on z and its tag. One
must justify a common radix or compare polynomial coefficients
before using this equality on incoming digits. Estimate 5–12 kB
and seconds of generic theorem checking for this bridge.

## Common radix for the actual incoming digits

Form a batch of RetainPacked2752.Output, with a fixed incoming bit,
by listing the four old tags at each positive z≤d and only tag zero
at z=0. Use the indicated four weights, including zeros. At any R,
let A(R) be secondPart times oldest.read from the preceding bridge
at E=R, H=R^(q+1). By induction on the length of the z range the
batch value at blockMass is the sum of blockTags. Thus A(R) equals
Pool.readBlock on that batch. In particular by Pool.total_eval
there is a natural polynomial P with P(R)=A(R) for every R.

Take h=log2(A(1))+1, L=2^h and compute the entire digit vector as

    r ↦ (A(L) shifted right by hr) mod L.

This equals the coefficient of P at r by packed_digit, since A(1)<L
even for A(1)=0. By the same argument with radix 1+A(1) it also
equals Pool.pooled at r, hence by Pool.pooled_eq it equals the
batch value at incoming with all the original, possibly different,
radices. This comparison does not require any bound on the weights
or on the sum of the ages. The incoming bit does not affect the
calculation and the result holds at every r, including absent digits.

Estimate 3–7 kB more Lean for the bridge and bit shift. For timing,
use q=12, y=3, k=x=1, ty=2, stage 5 and width 16 with all old
weights of order 2^512. Evaluate at the common radix and compare
residues of batches with different weights. This tests the full
bivariate calculation, including its sparse digit layout, before
deciding whether to use it in the dense step.

### Common-radix timings

For i=0,…,31 let a=2^512+31i+7z at old count z, and use weights
(a,3a+1,5a+2,7a+3). Use the profile above and tx=0. For each i
reduce A(L) modulo L−1, sum and compare to the sum of A(1), using
the dynamic L above. Each equality was checked by the kernel with
no axioms. This tests arithmetic speed, since the comparison alone
does not imply any individual digit equality.

| Calculation | Time for 32 | Peak sampled bytes |
|---|---:|---:|
| List of individual blockMass terms at common L | 738 ms | 685867008 |
| Three Horner rows at common L | 356 ms | 555253760 |
| Replace spare multiplication by two shifts and additions | 386 ms | 561741824 |
| Individual terms at fixed L=2^576 | 314 ms | 521043968 |
| Three Horner rows at fixed L=2^576 | 246 ms | 487374848 |

On 128 batches the dynamic Horner calculation took 1.16 s and
738656256 bytes. The individual dynamic run exceeded a 1.2 GB
scratch watchdog and was terminated. Across q=6,…,28 the dense
count of (k,x,tx,y,ty) is 470534 per stage, mode and width, by
summing (1+3[x>0])(1+4(q−k−x)). Even 246 ms per 32 across this
count would take 3617 seconds. This is a single-profile projection
and includes a residue check, but does not include digit extraction
or rank application. The fully bivariate word does not currently
offer a credible schedule. Keep the univariate rows separate for
the rank transpose.
