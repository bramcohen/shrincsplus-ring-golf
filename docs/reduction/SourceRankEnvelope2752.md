# A single upper rank per active count

For a cutoff h one can remove both k and the entrant split from
the expensive part of each broad rank application. Keep c=k+n
where n=e+l. This also eliminates those two indices from later
menu lookups when the admissions of degree at least h are charged.
In the following, narrow means n<h. When h>6 the terms 6≤n<h
still use the original open rule of the Walk.

## Upper vector

Fix block kind, incoming mode and, at an ordinary step, one output
bit and tag. Let R(k,e,l) be the nonnegative vector over survivors
s=0,…,c of the exact rank before admission and the common stage
multiplier. Sum contributions to equal outputs first, including
the reset of the tag at full survival. At seven use the vector of
selected mask weights instead, keeping separate each (r,d,m′)
of [WalkBill](Uniform2754WorkerThreeWalkBill2752.md) §4 and mode.
Missing entries are zero. For A=2^α define the vector

    V(c) = max_{k+e+l=c, e+l≥h} A^k R(k,e,l)

with the maximum taken separately at each coordinate. Then
R(k,e,l) ≤ V(c)/A^k on that part of the domain. In particular
no factor depending on s is moved into admissions. If a comparison
is made before the final tag reset, separately bound all four tags
and add them at s=c. Do not take the maximum of colliding tags.

For ordinary application let F index one fixed panel consisting of
x,tx and the residual count and tag. Collect the states w in the
given mode reaching this panel at c. For each such state n=c−k
is fixed. Its admission coefficient summed over the split is
g_n(w)=[X^n] RefinedGate(w,X,X). Form just the scalar

    B(c,F) = sum_{w reaching F, n≥h}
       mass(w) D^(q−n) (16R_book)^(q−c) g_n(w) A^(c−k).

Emit B(c,F) V(c)/A^c over s. All divisions may be postponed or
rounded up at fixed precision after summing. The estimate follows
by multiplying the vector inequality by each nonnegative
coefficient and summing. The residual min(y,q−x−c) and its tag
reset are independent of the split. Thus no hidden dependence
on e or l remains. This gives a positive linear upper operator.

At seven fix x,tx,y,z,ty,tz and c instead. The hot and cold
callback for a vector coordinate uses only these fields, c,
the survivor count, r,d,m′ and the load. In particular the cold
budget q−c−x does not depend on k. The same B formula applies
including the direct start as a separate mode. Charge the original
ceiling for each tariff. Backward induction on continuation bounds,
or forward induction on masses, now proves an upper price for
every width. All terms with n<h use the original rule. The root
that vanishes in WalkBill stays outside this comparison.

A smaller trial saving just the entrant index uses the maximum
of R(k,e,n−e) over e separately at each k,n, without any A.
Both trials require only the degree-n coefficient of one product
of scalar linear factors on the broad side. At fixed x,y,z,tags
the cold vector is unchanged when k is summed out at fixed c.

## Arithmetic and margin

[SourceRankEnvelope2752.py](scripts/SourceRankEnvelope2752.py)
generates the modified upward replay from the original C++ driver.
Use arguments `12 5,3 5,4 6,0 6,3 6,4 6,5 8,0 8,3 8,4`. The
second number zero denotes the separate-k trial. Otherwise the
code stores V(c)/A^c and shifts up by αn at application. This is
exactly the displayed scaling. At seven the input groups have
already summed equal selected coordinates, and at other steps
the generator explicitly sums equal outputs before the maximum.
The replay keeps the original uncompressed loop order in places
to isolate the margin. The saved baseline pairs enter only the
excess report. The three original ceilings at q=12 total
0.599609169 µG.

| h | α | Excess µG |
|---|---:|---:|
| 5 | 3 | 0.007758440 |
| 5 | 4 | 0.004079978 |
| 6 | separate | 0.000215107 |
| 6 | 3 | 0.000275086 |
| 6 | 4 | 0.000225670 |
| 6 | 5 | 0.000217442 |
| 8 | separate | 0.000000014 |
| 8 | 3 | 0.000000017 |
| 8 | 4 | 0.000000014 |

SHA-256 of the h=6,α=5 replay is
`f160587ad0c80b7df44b6b5ad20df58ebb40c59abbf45c3c93601561711b3608`.
For h=8,α=4 it is
`414d9650c7b8c566c2155bb64537341a977ccf7d90792fa8a8fdf70cdfe0ace9`.
A positive excess means the trial would need a joint or amended
budget. The result for one load cannot settle the sum.

## Cost before Lean

For one rank output channel and one stage and width sum over
q=6,…,28 and h≤c≤q−x, with panel multiplicity
(1+3[x>0])(1+4(q−x−c)). Multiply this by respectively
sum_{n=h}^c(n+1), c−h+1 or 1. The counts of vector applications
are as follows, including empty panels.

| h | Original | Separate k | V(c) |
|---|---:|---:|---:|
| 6 | 9946350 | 953580 | 186484 |
| 8 | 7392154 | 610995 | 129591 |

At h=6 multiplying by c+1 before summing gives 146177190,
13217640 and 2072484 survivor positions. The six broad channels
of [BroadClasses](SourceBroadClasses2752.md) may use the same
construction by applying the maximum after the positive class
decomposition and before summing modes. At 30 µs per scalar
times vector the final column for six channels, six stages and
three widths would take about 604 seconds. This excludes forming
the scalars, constructing V, all narrow terms and block seven.
Estimate 25–60 kB to formalize the vector majorant and panel
application. The timing is a planning assumption. The result
does not yet fit the total budget.
