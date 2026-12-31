# Shorter Product slots with the same lane comparisons

Flag PS refines ProductBatch at 0cc2e83de and its merged variant
at 1ae4bcd6d. Keep the same 33 cells, cap nine, fixed d=2,
scalar branch and proof obligations. Spend 0 μG. This changes the
internal arrays used to prove checkStepAt. In particular the
checked successor pages still have the full padding of CellCommon
at 3390f1aff. No smaller stored pad is assumed for arbitrary callers.

## One lemma for both widths

Write R = 2^144. For stage j put e = 3 if j = 3 and e = 0
otherwise. Require the original activeShiftB test for every term.
It implies s ≤ e. Put h = 48+e and L = h+13. The last digit
of the input that can be read in a supported term has index

    47 + s + i ≤ 47 + e + 13 = L−1

where i is a validated edge shift. Thus replacing every **local**
successor word P by P mod R^L preserves every term. This follows
by writing P = low + R^L high and dividing by R^(s+i). The high
part is divisible by R^48 and vanishes under the panel mask.
The scalar top is still at index zero, which survives as well.

A sufficient scalar lemma in Lean, independent of the bank type, is

```lean
theorem low_window (R P L w d : ℕ) (pos : 0 < R) (fits : d+w ≤ L) :
    (P % R^L / R^d) % R^w = (P / R^d) % R^w
```

Write L = d+w+k with k natural by fits. In the division argument
above the quotient at d differs by R^w times R^k times the high
part. Positivity guarantees a nonzero divisor. Apply the lemma with
w = 48 and d = s+i. For a checked single word the mask remainder
is exactly the remainder in this lemma.

Pack these low parts at stride L and compute the PB convolution.
In each slot t keep h digits starting at degree tL+13. At offset
r<h, multiplication by the shift polynomial requests input
tL+r+i ≤ tL+L−1. The coefficient argument of NonceProductAudit
applies to all degrees including discarded stripes, since each
input digit is still below 2^76 and total edge weight below 2^59.
For each flat edge broadcast the weighted top to h digits only.
The result projects to exactly the requested window at each s≤e.
It need not agree at other shifts. For example retaining 61 digits
at j=3 could lose input index 63 at s=3, i=13, r=47.

Take six cells for j=3 and seven otherwise. The product sum
including all discarded coefficients fits in at most

    144 · max(6·64+13, 7·61+13) = 63360 bits.

At the shorter stride a mixed-width batch must still distinguish
both shapes at j=1. Keep PB's per-cell extraction. Repartition
by cell only between completed stages. Issue pages to the next
stage with the same cell key and rank. This changes the scheduling
dependency across j=3, not the recurrence. More precisely the
induction invariant is the original comparison and well-formedness
for every projected cell page, independent of its previous batch
index. A fresh partition preserves this invariant by checked lookup
at that index. Never equate equal slot numbers across partitions.

## Eight splits

After gathering by split use 55 digits per slot. The panel uses
at most positions 0 through 50. Store four top copies at 51
through 54. For each original quota shift, masking after shifting
reads positions 0 through 47 and 51 in the shifted slot, with
highest input 51+s ≤ 54. Terms at the same address can merge
only after rounding their individual weights. Use the checked
pay + 2^135 ∑ w < R² test of ProductBatchFuse. In each formal
sum slot the panel is at most (R+1)(R^48−1) < R^50 by top
domination. Adding u R^51 with u<R² leaves the whole slot below
R^54. Hence no carry crosses a slot, and extracting the four
digits starting at 51 returns the exact top including any overflow
above the first digit. As in PB, test u+2^68<R before projecting
individual panel coefficients. This accommodates eight splits in
144·55·8 = 63360 bits. Regenerate the full padded pages after the
usual 68-bit rounding. The width bounds concern individual numbers,
not the peak memory of a proof or a shared table.

## Replay and resource sensitivity

Run `python3 -I -B docs/reduction/scripts/NonceProductStride2752.py`.
The script adapts ProductBatch2752 at 1ae4bcd6d. With width 16
cells first the seven-cell schedule includes a mixed batch. I
checked all 33 rational fixed-d triples against the Targets script.
The full 84-row totals rounded upward are 28079.496725589,
9623.986783155 and 7034.283003746 μG. No comparison to the separate
archived report is used. The script does not prove the physical
reduction, rank decoding or kernel cost.

| Count | PB | PS including term merge |
|---|---:|---:|
| Contractions | 132028 | 112230 |
| Edge visits | 1414286 | 1203202 |
| Shift contributions | 10246191 | 8718542 |
| Grouped terms before merging | 1885129 | 1848038 |
| Grouped terms after merging | 1678599 | 1641508 |

Here the PB after-merge column uses ProductBatchFuse. For constant
per-operation costs and the corrected PB model the incremental
break-even CPU seconds relative to Fuse are

    (33/32) · 55749.16 · (a/2 · 19798/844460 + b/4 · 37091/4572309).

This gives 1522.75 s at a=2 and b=1.5, or 2496.58 s including
the preceding Fuse reduction relative to PB. Charge no measured
saving. Reserve 12000 B for extra projection and partition proofs
beyond Fuse, high proof and scheduling risk. Even the optimistic
a=1.5, b=1 sensitivity needs 32991.57 Product CPU s, exceeding the
LC18 room with 727 launches by 1749.23 s at zero missing body cost.

As an alternative ReaderStride2752 at faec26ebe changes internal
digits to 142 bits, allowing seven cells even at j=3. Against
its mixed schedule the 2100 extra PS contractions cost about
142.97 CPU s in the central model. PS keeps the 144-bit fields
and original top bounds without new radix transport or a tighter
overflow test. It requires regrouping on both sides of j=3.
Measure that trade on whole stages and take one variant only.
