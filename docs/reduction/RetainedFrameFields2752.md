# Shared HT3 frame fields for retained joins

Use one lemma in SignLogRetainedTopBands2752 for both firstAtDepth
and topAtDepth. With w the frame word constructor, the statement is

    ∀ {j d e : Nat}, 2^d ≤ j → j < 2^(d+1) → d + e = 8 →
      w j - origin j = w (j - 2^d) ∧ level j = w e

The inequalities ensure j is positive and log2 j = d. For any
natural a and b with b ≤ a, write a as (a−b)+b. The word map
preserves addition, so cancelling w b on the right gives
w a − w b = w (a−b). In particular j decomposes into its index
and origin, and 8 decomposes as e + d. These identities work
even when the word map wraps.

For the first parent substitute j−2^d = i, so i ≤ j < 412 and
e ≤ 1. Both word values convert back to naturals exactly. Apply
firstMergeWord and the packing argument of RetainedFirstBandCost2752.
For all subsequent parents take e = shallow K 3 + 1 + m. Split w e
using addition and commute the tag to the front of the bitwise OR.
This leaves the existing definition of parentHeader.

The original two proofs took 322 ms of combined type checking in a
standalone model with firstMergeWord as a hypothesis and a simplified
shallow function. The comparison concerns only the two conversions.
