# Project at the panel before rank multiplication

Combine [WalkAgeCaps](WalkAgeCaps2752.md) with
[WalkWidthCharge](WalkWidthCharge2752.md) at b=2 for the
width merge. Here a,b refer instead to the two count caps
and t to the tag threshold. This calculation applies only
through step six. The hot read at seven needs the actual x.

## Equivalent panel

In an admission term write n=e+l, c=k+n and
r=min(y,q−x−c). In the normalized step include in its
scalar the old mass, g(e,l)/D^n and
1/(8·(16R)^(1+c)). Compute these from the original
pre-step fields, including any saturation rule of the
chosen model, before projecting. The rank multiplication
then needs only

    (mode, c, min(a,x), π(x,tx), min(b,r), π(r,tr))

and the narrow split (n,l) or the broad indicator. Here
tr is the old y tag reset at r=0. Do not forget to include
the broad factor 2^(αn) on the scalar when the common
vector is stored at scale 2^(−αc) as in SourceRankEnvelope
at 16e20263b. Use fresh rank kind at step one separately
for each width, and one kind after step one.

For a narrow split the omitted k is c−n. The vector of
rank outputs thus depends only on the remaining fields and
the split. For the broad side the bound already removed k
and the split. Each rank output (h,s,i) at either side
sends mass to

    (h, s, c−s, min(a,x), min(b,r), π(c−s,i), π(x,tx), π(r,tr)).

Use i=0 when s=c. These destinations are independent of
the omitted fields, including x and r above their respective
caps. Sum the scalars at equal keys before multiplying by
the common vector. This is distributivity for nonnegative
rational maps. It applies to starts as well, even though
the start admissions still require the full unprojected
inputs. It also allows summing vector entries with the
same projected output bit, survivor and tag. For a broad
vector apply its bound **before** that last summation.
A new upward arithmetic implementation needs a separate
rounding check.

For a packed vector put one digit per (h,s,projected tag)
in survivor order with tags within a survivor, then bits.
For a given panel suppose row i has nonnegative integral
scalar w_i and integer vector v_i at common scales. If
∑_i w_i max_j v_ij < X then the jth base-X digit of
∑_i w_i pack(v_i) equals the complete dot product at j.
Indeed distribute the products and reorder the sums.
The displayed inequality prevents every carry. A possible
conservative test uses max_i,j v_ij times ∑_i w_i instead.
Mixed scales must be aligned first.

## Dense counts

    python3 -I -B docs/reduction/scripts/WalkProjectedPanels2752.py

For ordinary tags use the image sizes of WalkAgeCaps. At a
fresh start each positive x or r below t has only two tags,
and each count at or above t has only one. For all q=6..28
and 0≤c≤q, count each pair of represented counts X≤a,
Z≤b with X+Z≤q−c, times their tag multiplicities. This
overcounts impossible panels. Each admits at most
choose(min(c,h−1)+2,2) narrow splits for cutoff h and
one broad term if c≥h. In the table h=6, with one fixed
ordinary bit or one fresh mode per column.

| a,b,t | ordinary narrow | ordinary broad | fresh narrow | fresh broad | combined products |
|---|---:|---:|---:|---:|---:|
| 5,5,3 | 619744 | 22793 | 319172 | 11700 | 9072346 |
| 4,4,3 | 537559 | 19904 | 261081 | 9661 | 7740566 |
| 5,5,5 | 1351783 | 48992 | 476261 | 17325 | 17956438 |

The last column takes ten ordinary modes over steps two
through six, and eight fresh modes including three at step
one. It assumes each whole tagged two-bit output vector
fits a single scalar-times-word product. SHA-256 of stdout
including the additional cutoffs and LF is
`6bc1031101e1d71d16eb724b7691168fa90f7280e7817b9f24aebe637d133258`.

At a speculative 30 μs per such product twice, the three
rows require 544, 464 and 1077 seconds respectively. This
replaces the corresponding rank application model, including
the narrow part absent from LowBillTrades. These vectors are
wider than a single-channel probe. There is no timing or
memory guarantee. In particular the cost excludes constructing
each scalar, table generation, digit extraction, fresh input
preparation and the entire terminal calculation.
