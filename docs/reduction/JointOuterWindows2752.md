# Pricing the two outside slot ranges (staging)

Let t < 44 and fix a flag f. Write S for the prefix v.take t.
The window starts with x = site K I S t (t/4) f false and
y = site K I S (t+1) (t/4) f false. For t < I.j it is exactly
[x,y]. Otherwise its length is min 46 (t+10) − t ≥ 3. The
third entry is at t+2, even at t=43 where it is the last
allowed date 45. These facts follow by unfolding range and
mapping the offsets.

For an earlier root matching L.first to I.j, read the exact
firstTwo fee by Cert.charge. Apply early_sel, using live_next
for x ≠ 0 → y ≠ 0 and the first two actual selection bounds.
For t ≥ 36 with I.j < t read lastFew by Cert.charge. If K,I
satisfy Positive, then 1024 < I.u * 2^(t+2), so the third
entry is strictly positive by Positive.live. Hence the tail
maximum is positive by tail_site at age zero. Apply late_price
to x,y and the actual drop-2 tail, getting the entire plain
budget for late_sel. For the latter, dividing the tail maximum
by K.unit gives a number ≤ 1 provided the maximum is at most
K.unit. The upper bound is a separate numerical obligation.
