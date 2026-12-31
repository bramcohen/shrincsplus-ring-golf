# Piecewise exact root scan and refreshed launch prices

| ID | Stage | Owner | Risk | Evidence | Δ μG | Δ B | Δ CPU s |
|---|---:|---|---|---|---:|---:|---:|
| W22.T18 | 3 | astra-w22 | high | TopAllowanceCheck segmented minimum | 0 | +16000 | −22.60 sensitivity |
| W22.TR14 | 2 | astra-w22 | high | WF364 four families | 0 | 0 | 72317.33 / 73420.44 total |

## T18

At 339386afd, TopAllowanceRows and TopAllowanceCheck agree
with the signer manifest. The latter reached 14578647040 B
in WholeFresh2752 at 0e1231541. Preserve the exact conclusion
of root_checked and both sheets. No change to the 2^64 scale,
credit, numerator, tail approximation or checks of child sheets.

For a pair p write line p i = p.1 + p.2*i. For nonempty L,
cost L i is the minimum over members, by the singleton and
cons equations. Suppose p belongs to L and is minimal at a
and b. Then it is minimal throughout the closed integer interval.
For any competitor q with slope at least that of p, add the
slope inequality times i−a to the price inequality at a. For
smaller slope, use the endpoint b. Expand each line at b as
the price at i plus slope times b−i. Bound q's increment by
p's increment, then cancel p's increment. Ties and a=b require
no division. In particular the proposed Lean statement under
Uniform2752.Top.Allowance is

```lean
theorem cost_segment (L : Sheet) (p : ℕ × ℕ) (a b i : ℕ)
    (mem : p ∈ L) (ha : cost L a = p.1 + p.2*a)
    (hb : cost L b = p.1 + p.2*b) (ai : a ≤ i) (ib : i ≤ b) :
    cost L i = p.1 + p.2*i
```

Represent a segment by positive length h and two line indices.
At state (i,r,w) take a=i+1 and b=i+h. Check membership by
successful indexing, and the four cost equalities for the two
chosen lines. For h iterations update

    r' = up r once
    v = r' * (line p (i+1) * line q (i+1))
    increment = (v−w)*tail i
    next = (i+1,r',v).

For every initial r,w, after the segment with sum A and final
state (i+h,s,z), the invariant for every remaining length k is

    increments L R (h+k) i r w =
      A + increments L R k (i+h) s z.

Induct on h with the selected lines fixed and their pointwise
equalities on the remaining interval. Zero steps give A=0.
One step uses cost_segment twice, making v definitionally the
rowBill after rewriting. Apply the hypothesis at next and
associate addition. This argument preserves natural subtraction
even without assuming monotone bills. Compose by induction on
the list of segments and require total length exactly size.
Start with i=0, r=scale, w=rowBill L R 0 scale and add w*scale
once. The terminal remainder is zero. Compare to the original
integer threshold. This gives rootFits by rewriting rootTotal.
Only the compact checker should be decided by the kernel.
Use a single pass first. If needed, certify chunks with explicit
starting and ending states, matching both r and w at every join.

Run `python3 -I -B docs/reduction/scripts/NonceTimeRoot2752.py`.
The pilot constructs 68 segments of length at most 256, with
25 lines per side, and checks all 7183 transitions against
the full minimum independently. Slack in integer units is
3516574208385396126778987351648074489547923803638637770440.
Excluding common row zero the direct method evaluates 359150
lines. Counting two minima per side per segment and two active
lines per update gives 21166, plus indexing and equality tests.
The CPU sensitivity assumes 40% of the 60.06 s clipped body
scales with that count and ignores extra checker overhead.
Charge any extra launches separately. No RSS reduction or
actual speedup has been verified.

## TR14 replaces the schedule in TR11–13

Withdraw the WB360 schedule following WholeFresh2752. The 710
new CPU pairs in add.tsv all agree with NonceTimeMore2752.
Drop my five extra pre-redirect size mismatches, namely
Uniform2754 RaisedLedger, Remaining, Limited, RetainedLedger
and PairedLowComplete. They total 2.19 clipped seconds. The
new S sample has 967 observations and 1380.83 body seconds.
All other TR13 groups stand. At WF364 add four launches and
replace the S projection by 1380.83·7258/967. This gives
17232.537861 residual and 55084.795204 or 56187.902460 fixed
seconds. At the 95.07% proxy the gaps are 3866.93 and 4970.04
CPU seconds before omitted work. No T18 credit yet. For the
same 2152 observations and 8228 unpriced bodies the flat
alternative totals 64062.60 / 65165.70, the pooled alternative
75369.98 / 76473.08. Add no WTF6/7 delta on top of these.
