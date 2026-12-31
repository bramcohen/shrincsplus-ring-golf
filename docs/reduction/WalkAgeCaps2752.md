# Saturate the two older ages at different thresholds

Use the same rank and hot rules as [WalkTagTrials](WalkTagTrials2752.md)
and its policy 4 at threshold t. Choose 2≤t≤b≤a.
Keep k,x and the mode. Store y'=min(y,a), z'=min(z,b).
The key comparison is that **the same clipped counts** work
for every step, even when a successor uses a smaller admission
budget. The trial keeps the fresh starts, including the direct
start at seven, separately until they first make a deposit.

## Invariant

Use the finite ordered tags of WalkTagTrials. Write π(n,i)
for policy 4 at count n. Match an exact and an upper key when
the counts are related as above and the three stored tags are
the respective π images of the original tags. A useful identity
is π(m,π(n,i))=π(m,i) when n=m or both counts exceed the
threshold. In propagation use a more general relation:
allow any stored tag above the original in flag inclusion,
with the correct zero tag at zero count, and in the image of
π at the stored count. Indeed a tag already raised at a large
count can stay raised when clipped below t later on.

At an ordinary step put M=q−k−x. Form the corrected WalkBill
admission polynomial with the stored counts and tags. Use
spare factor 1+N(E+H) if y'<a and z'<b. Otherwise use
1+v(E+H) for all M−y'−z' spares, with v=D/2048 and N≤v.
This covers all removed factors. The first two positions of
either age are never removed if present. The remaining actual
y factors are 1+vH and z factors are 1+v(E+H). The additional
spares also dominate any actual spare. The stored prefixes
dominate by tag order, so the entire product dominates
coefficientwise. Simply treating all removed positions as
ordinary spares would in general be unsound when N<v.

For a rank outcome with c=k+e+l let L=M−e−l. The new
x comes from the rank and the new y from x. Store them with
their respective count rules. The old z disappears. For the
new z use

    min(b,min(y',L)) = min(b,min(y,L)).

This uses b≤a. The reset test for zero gives the same result
on both sides. On positive counts the carried upper tag still
dominates the lower tag and applying π at deposit only raises
it. Projecting before clipping an age at a or b gives the same
tag as projecting after that clipping, since both caps are
at least t. This proves the successor invariant for every term
independently. Fresh deposits use the same argument starting
with true counts. The invariant does not compare unrelated
counts by a general monotonicity claim.

## Terminal comparison

Keep the admission comparison. In the cold calculation at
budget L take Y=M if y'=a, else Y=y'. Where z participates
take Z=M if z'=b, else Z=z'. Where z does not participate
continue to use zero with zero tag. These are separate upper
limits and need not jointly fit. For each old flag choice let
r be the number of z flags. Its new counts are

    u=min(Y,L−r),  w=min(Z,L−u).

The value of u and the total u+w=min(u+Z,L) are at least
the original ones. Moreover u≤L−r and Z≥r when z participates,
so the old flags all still fit. Keep their factors unchanged.
Additional ordinary y factors replace ordinary z factors or
spares. Additional ordinary z factors replace spares, since
the ordinary factors are ordered

    1+2U+2V ≥ 1+U+2V ≥ 1+U+V.

Thus every old candidate is dominated prior to the coefficient
maximum. The hot comparison uses unchanged x and upward tags.
Take the same upper ranks and tariffs, then sum the nonnegative
terms. This proves terminal comparison. Backward induction
with the successor invariant proves the bound for the entire
sum. The extra admission and cold rules are disabled at the
direct start at seven. Its admission cache has a separate
key, even when its true y or z is a saturation threshold.

## Replay and size

Use the tree at 16e20263b as in WalkFrontPools.

    python3 -I -B docs/reduction/scripts/WalkAgeCaps2752.py "$tree/docs/reduction/scripts" 12 29,29,3 3,3,3 4,3,3 4,4,3 5,4,3 5,5,3 5,5,5
    python3 -I -B docs/reduction/scripts/WalkAgeSizes2752.py

The trial used the cached load input. Count keys before sparse
elimination for one output and mode, summed over q=6..28.
At y'=0 there is one tag, at one three, at 2 through t−1
four each, and at t through a one each. This gives a+3t−3
possibilities for age two, and likewise b+3t−3 for age three.
The total per load is at most 4 choose(q+2,2)(a+3t−3)(b+3t−3)
by counting k,x first. The counter enforces the further
constraint k+x+y'+z'≤q. The last column gives excess over
installed load-12 widths in billionths of one μG.

| a,b,t | keys | q=28 | excess |
|---|---:|---:|---:|
| 29,29,3 | 949785 | 122178 | 20675797 |
| 3,3,3 | 386426 | 38086 | 98108449 |
| 4,3,3 | 419615 | 41651 | 45450240 |
| 4,4,3 | 455565 | 45544 | 24342106 |
| 5,4,3 | 487630 | 49155 | 22172223 |
| 5,5,3 | 521826 | 53043 | 20878535 |
| 5,5,5 | 1500606 | 153321 | 745815 |

SHA-256 of the seven lines beginning with 12, including LF,
and of the seven size lines respectively are

    5266f18ca911d656112a970b3c601c489dde8b2cef52cf8f6b94ecf454e037ea
    0d17041c39b8edce4a83b3ae68e94eb3dd6341260e4be7c46e3cd5716c7fc694

At a=b=4, t=3 there are 455565·6·2·3=16400340
output keys over stages, ordinary modes and widths. Even
at 10 μs each twice this is 328 seconds, excluding all
fan-out, start and tariff work. The proposal requires
a larger-load check before pricing. It does not establish
a resource fit.
