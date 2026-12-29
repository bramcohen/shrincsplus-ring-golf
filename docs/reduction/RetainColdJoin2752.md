# Terminal prices with two cold profiles

Use the [Walk fee calculation](scripts/Uniform2754WorkerThreeWalkFees.py)
after the [degree cutoff](RetainCut2752.md). For a selected key (d,s,m,r)
and a fixed triple (c,x,tx), keep each hot contribution with its two
cold exponents p-t and D-k. Its remaining dependence on the tag d in
the cold calculation is through the test d ≤ 1. Use 0 as representative
for a true test and 2 otherwise. The hot calculation tests only k, x
and tx of the state, since all four warm and cold choices are false.
Thus the hot contribution can use the state (c,x,0,0,tx,0,0).

Emit a list of the two exponents and representative tag, weighted by
the two hot terms with their tariff values added together. Omit a zero
coefficient. Evaluating with the cold profile of the original state
recovers a term of the lane sum. Concatenating over all its original
indices gives the full lane price without any range changes.

Expanding the selector list by this construction multiplies the hot
coefficients by the selector weights. Sorting and combining equal keys
preserves the value at every cold profile. Consequently the combined
lists can be calculated once for each selector and pair (x,tx) and
reused at all y,z,ty,tz.

At load six and width 16, the [two-profile replay](scripts/RetainColdJoin62752.py)
uses 885 distinct choices of selector and (x,tx). Of these, 477 have a
nonempty result, with 1,842 nonzero coefficients in total. The script
checks the cold dot product against the original formula at every
visited state and digit. The complete numerator agrees with the
[exact replay](RetainExactSix2752.md), giving 218,599 ticks.
