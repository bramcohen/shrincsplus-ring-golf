# Fixing the thresholds and the remaining numerical statements

## Approach and estimate

Use the common threshold choice in WalkBill §6. Check the integer
ceiling formula against all 27 high-load pairs. The script in
scripts/RetainThresholds2752.py compares the weight from the pooled
bank and the width constants with the replay weight, then checks
both ceilings for each pair. All agree.

## Proof and cost

At load q and width u, write a for widthAtom times Load.pooled and
d for widthDen. Above load 19 use two ceilings, at v = u^q and
v = 2^192. Each equals (10000 d v + a − 1) divided by a with
natural division, since the weight is a/d and a is positive.
Equivalently the quotient is the least n with a n ≥ 10000 d v.
The grid theorems apply to any threshold function, so no numerical
positivity test is needed in Lean to use this particular function.
For loads six through nineteen loadCuts already chooses settingsAt
and ignores the high-load argument.

Use empty plans as the default hints. The unconditional fallback
in RetainDemand2752 supplies every requested row. Any other hints
give the same score by floorScore_eq twice. This permits independent
calculations to use shorter plans. Compare the resulting integer
score against the corresponding published upper. By upper_le this
implies the exact target comparison. Apply floorTotal with the
three small bounds and the two grid facts supplied by
withWalkInputs2752. Thus the only remaining premises are the
69 integer score comparisons. Only substitute the functions in
these implications. No evaluation of score terms or reduction of
thresholds is part of the symbolic proof.
