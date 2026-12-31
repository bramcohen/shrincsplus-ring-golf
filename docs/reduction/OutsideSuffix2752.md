# One suffix scan for six outside fee tables

Use the six Uniform2754OutsideStored modules named below,
at 315d20a4c. Keep their separate physical proofs, selectors,
checks and initial inequalities. Replace just the row producers.

| Module suffix | N | Offset o | Step d | A | D |
|---|---:|---:|---:|---:|---:|
| ExceptionTable | 40 | 0 | 12 | 30 | 2048 |
| DepleteTable | 40 | 0 | 12 | 30 | 2048 |
| DepleteWholeTable | 62 | 0 | 16 | 41 | 2048 |
| FutureTable | 62 | 0 | 16 | 28 | 2047 |
| OverlapLeft | 67 | 0 | 11 | 30 | 2048 |
| OverlapRight | 67 | 256 | 11 | 30 | 2048 |

## Recursion

Use S=2^48. Set V(m,b,p)=S if b≥N. At b<N use p=0,…,b
and fill any other checked field with S, except that the
exception table can use zero at p>b by its first disjunct.
Use m=0 through 4 in ExceptionTable, and only zero elsewhere.
Walk b in descending order. At b the relevant tokens have
lower < o+db+37 and jump j>b, with the original jump at
that offset and stride. In FutureTable keep levels through
six with multiplicity 15 at level six. Else use the original
ten levels and unit weights.

For a relevant token let k be the largest p≤b for which
p=0 or lower≥o+d(p−1)+37. This is the maximum of zero
and 1+floor((lower−o−37)/d), with signed floor. Since j>b,
the exclusion of a hit at p−1 for 1≤p≤b is precisely the
displayed lower test. Thus this token is eligible exactly at
p≤k. Put its multiplicity times V(m,j,b+1) into bin k.
The row suffix sum from p through b equals the required
due sum. Indeed every token appears in one bin and that
bin occurs once in exactly these suffixes. This includes
coincident tokens with separate multiplicities.

Put P=ceil(A·suffix/D). For m=0 set V=min(S,P).
For m>0 use min(S,max(P,V(m−1,b+4,p))). Every read
has larger b and if internal has previous position at most
the new b. The descending invariant gives defined rows.
Every output fits 49 bits. On a field below S, multiplying
by D proves the corresponding payment inequality and the
extra continuation bound holds by the maximum. At S use
the saturation disjunct. Pack by shifting each field by 49p.

These are the least feasible fees on p≤b among assignments
with the same terminal S. Indeed if another fee equals S,
the comparison is automatic. Otherwise its payment and
applicable continuation inequalities lower bound it by the
same maximum using its own children. Induction and positivity
complete the comparison. The original initial upper bounds
therefore survive. Still recheck all six original tables,
including the out-of-triangle conditions.

## Replay and trade

Run `python3 -I -B docs/reduction/scripts/OutsideSuffix2752.py`.
Output SHA256
`815ae75b81460bf41be194c0e260169ddc203f3e1ba01d3cc96a38cfde033f3e`.
All initial fees match. Of the triangular fields, 5918 change,
each from saturation to a smaller value. For instance in
DepleteTable at b=39,p=0 the literal is 281474976710656
and the least fee is 189665755791360. Literal equality would
be false. Retain only the inequality interface.

G9.7 neutral 0 μG. Remove 68330 B of row bodies and allow
20000 B for the shared generator and adapters. Save 48330 B
or 33028 B after reserving 15% of the full 102012 B for
SourceStructure row 9. Medium proof risk. Allow +25 s
for relevance filtering, 20738 contributions, packing and
renewed checks on formerly saturated positions. As a sensitivity
estimate use two passes of roughly 600000 elementary steps
at 20 μs each. Do not credit speed from the suffix identity
unless the verifier checks are changed too. The original
triangular nonsaturated fields visit 211509 tokens before
eligibility testing. Measure the new closures before adoption.
