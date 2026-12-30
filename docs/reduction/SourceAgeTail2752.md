# Absorbing upper class for the Walk

Use a cutoff h≤q. The ordinary key is (k,x,y,z,tx,ty,tz) with
k+x+y+z≤q, plus the mode. At total count at least h, forget y,z
and keep the other fields and mode. This is an upper valuation
for the entire class, including states with smaller counts when
needed in the simulation below. It retains both old tags.

## The upper callback

Set M=q−k−x. For the two old tags count fours as the number of
tags in {2,3}, and twos as the number in {1,2}. Make a list of
these fours, then twos, then M ones. Take its first M entries.
For stage rate v=den/2048 use the admission polynomial

    product_{a in list} (1+a v (E+H)).

Use exactly the WalkBill rank at each e,l. Write n=e+l and
c=k+n. Keep the new k',x',tx' and mode unchanged. Use x,tx for
the new age two, and M−n for the new age three, with tag ty
unless M=n, when it resets to zero. The new total count is

    c+x+(M−n) = q.

Thus after entering this class it never needs to return to an
ordinary key. At stage seven instead retain the hot price at x,tx
and take the cold price with y=z=M for d≤1 and y=M,z=0 for d≥2,
with the usual tags and cold budget M−n. All the choices of flags
in the maximum are unchanged. The pair M,M is a pair of upper
limits for the cold calculation. It need not be a legal state.

## Inductive domination

Relate a concrete state to an upper key with equal k,x,tx and mode
when its two old tags agree with the key or individually equal zero.
No count restriction other than legality is needed in this relation.
At block seven the actual badge multiset after truncation is a
submultiset of the indicated fours and twos, padded to M with
ordinary badges and spare positions. In sorted order each rate is
dominated in each of E,H by the corresponding upper rate. This
uses spare rate num≤v and the three separate cases of RefinedGate.
Thus every admission coefficient is dominated.

For a concrete cold flag choice the same choice is available at the
upper limits. Put N=M−n and let r be the number of z flags. The
new y count after clipping is N−r, at least the original count,
and the new z count is r in the d≤1 case. Hence all flags still
fit. Every ordinary z or spare factor removed is replaced by
1+2U+2V, a coefficientwise increase. For d≥2 the original z count
was already zero. Take maxima coefficientwise after this comparison.
The remaining nonnegative sums prove the terminal inequality.

At any earlier block use the same admission comparison. For each
fixed n,e and rank outcome the new age two and tag agree. The
concrete age three has count min(y,M−n) and its tag either equals
the representative tag or is zero. In particular when M=n both
reset. Apply the induction hypothesis to this new pair. This shows
that even if a concrete trajectory drops below h, remaining in the
upper class is sound. At ordinary keys keep the exact local step
and apply the inductive inequality at its destinations. Sum over
the original nonnegative prescriptions at every start, including
the direct start at seven. No assumption that prices increase with
the total number of followers is used.

## Arithmetic audit and estimate

[SourceAgeTail2752.py](scripts/SourceAgeTail2752.py) runs a variant
of the upward WalkBill replay. It uses the sentinel y=z=M when
M>0 and a large key is read. The validity test for a deposited
state remains unchanged. With M=0 the original admission and
residual already equal the upper ones. The program applies the
replacement before the first admission of each fresh start too.
It uses the original individual tariff ceilings and rounds each
width bill up to a billionth of a micro-unit. The original stored
bills are used only for reporting excess, never as upper inputs.

For q=12 run the script with arguments `12 0 2 4 6 8 10`.
The SHA-256 of the replay output is
`f0b934c9372b4c98cf3dbdafde0f7569f085f91b66db0436694bf7556f0f79fc`.
The original three ceilings sum to 0.599609169 µG.

| h | Upper µG | Excess µG |
|---:|---:|---:|
| 0 | 26.647104528 | 26.047495359 |
| 2 | 26.277408400 | 25.677799231 |
| 4 | 10.036838934 | 9.437229765 |
| 6 | 1.472382717 | 0.872773548 |
| 8 | 0.617840826 | 0.018231657 |
| 10 | 0.599770053 | 0.000160884 |

These are excesses over the published ceilings. Even h=10 does
not certify the original width claims. For a new joint terminal
budget, the available aggregate difference is 117.578906 minus
114.847216979, namely 2.731689021 µG. This is a necessary change
of comparison if using any of these rows.

The number of ordinary keys per mode below h is obtained by summing
(1+3[x>0])(1+8(h−1−k−x)²) over k+x<h. For fixed k,x the second
factor counts the y,z triangle including tags. An upper count of
tail keys is the sum of (1+3[x>0]) times 16 for M>0 or 1 for M=0.
At q=22 and h=12 this gives 43044+15225 versus 654787 originally.
At q=28 the corresponding counts are 43044+24753 versus 1700357.
The upper admission polynomial depends only on M and the two badge
counts apart from v. Thus the sum over the early split has binomial
weights and can use a precomputed rank transpose. In the upper
class the new two tags also do not depend on the split.

Estimate 45–95 kB for the simulation including the cold comparison,
without the underlying rank evaluator. At q=28,h=12 even 67797
keys times six stages, three modes and three widths is 3661038
visits. At 0.1 ms per visit that would take 366 seconds for this
load alone. Neither this timing assumption nor a viable budget for
the other loads has been established. A second compression is needed
even if the numerical margin permits h=12.
