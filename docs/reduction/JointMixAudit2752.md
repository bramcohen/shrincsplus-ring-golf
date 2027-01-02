# Support before the first mixture

**False converse.** A positive coefficient of a first upper row does
not imply the operation is available in the reference plan. Take width
16, q=5, j=1, nontriple, cap 5, c=0, flag 0. The early rate is 6.
Code 9 means forced day j+3=4, whose price is zero since the first
supported date is 7. Yet the rounded grid at min(first,2)=2 gives
a positive amount to age 2. Thus blend[9] is positive. Among 9704
selected bands, 246 have such a coefficient for *some* r in [0,2q+4].
This is an upper coefficient test, not a count of live histories.
The example uses the actual front rate in the Python plan. It does
not assert that every possible menu produces that upper row.

## Sufficient inequality for Dispatch

Fix a flag, entering count n, and a successor y. Index endpoint classes
by no endpoint and z=0,…,5. Write H for the corresponding nonnegative
physical amounts after uniform price transport but before splitting
the endpoint. Suppose H ≤ upperRef / 2^224 componentwise with zero
padding, and H vanishes on unsupported ages. For a triple use only
ages 0 and 1. Let v d y be a nonnegative upper bound for the successor
mass for code d, common to every age producing d. It suffices that
each **physically supported** code occurs in alternatives. Then

    ∑ z, H z * (∑ w : Fin 128, v (branch z w) y) / 128
      ≤ mixture alternatives (sieveRate q m n) (fun dv => v dv.1) y.

Here branch is 0 on no endpoint. On age z it is i+1 for the first
true oriented turn i≤z, otherwise either 0 or 7+z according to the
helper bit. The first six bits of w are padded oriented target bits
and the last is the helper choice. Average only after obtaining the
same bound for every path with those choices. The target orientation
depends on turn j, so fixing it first merely permutes the subsequent
six-bit cube. The helper choice uses the separate factor 1/2 from
the all-false case. The unused bit in the free alternatives contributes
no charge.

Group by code while retaining H. In 128 words the no-endpoint class
contributes 128 to code zero. At age z the free count is 2^(6−i)
for i≤z and each all-false count is 2^(5−z). Each class sums to 128.
Discard zero groups **now**. For each remaining code replace H by the
upper row, using nonnegativity. By FirstTerms.exact_mix this gives
exactly the corresponding wmix entry divided by 2^231. Pick one
occurrence in alternatives per surviving code. Its terms are distinct
by projection to the code, and all other terms are nonnegative.
This proves the inequality including the case of positive missing
upper coefficients.

A supported forced alternative has j+1+z at least the first live day,
so the corresponding site is positive for every flag by the basic
rate. Free alternatives are emitted even at earlier dates. For a
nonzero code let t be its action date. At each block b from j/4
on, carry the code if t≥4(b+1), consuming it otherwise. The code
entering each subsequent block is the original code if 4b≤t and
zero thereafter. Thus the unique nonplain operation is in block
t/4, including when t/4=j/4. In particular local changes and no
change can give the same successor code zero. Their first-row
contributions are additive. No unique branch can be inferred from
that successor. This construction requires the real ledger to emit
the positive forced sites and propagate their codes.

Run python3 -I -B docs/reduction/scripts/JointMixAudit2752.py.
The SHA256 covers stdout. The audit compares the seven basis counts
with the reference blend for 200 parameter triples at all allowed
rates, and checks the action date for every potentially supported
endpoint age in each band. There are 45555, 66897, 5592 free and
11913, 22183, 4177 forced class/code occurrences carried zero, one
and two blocks respectively. The comparison assumes the first
price bounds. It does not certify the grid or a Lean ledger.
