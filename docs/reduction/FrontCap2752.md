# A rate-independent field bound for the retained front

At 3ebc95883 the twenty RetainedFrontMainR files repeat the
width-zero walk for each of 30 indices. Replace these 600
checks by 30 bounds on the existing bin tables. Keep the 600
width-320 walks and all their rounded comparisons. This works
with individual literals or the block approach of
ReaderFrontBlocks2752 at 0612043c3 on bramcohen/astra-w21-measure. The following is a paper
proof and a check on the original data. No runtime credit yet.

## Statement

Use the namespace and opens of Uniform2752RetainedFrontWalk.
Take the maximum over all counts for one key, including all
columns and low indices. Using a maximum allows a lookup
bound without a proof of uniqueness or sort order.

~~~lean
def maxCount (rows : Rows) (M e : Nat) : Nat :=
  ((keyRows rows M e).map fun u =>
    (u.2.map Prod.snd).foldl max 0).foldl max 0

def fieldBudget (rows : Rows) (i : Nat) : Nat :=
  ((List.range 30).map fun M =>
    if i ≤ M then
      ((List.range 3).map fun e =>
        129 * maxCount rows M e * ceildiv (2^253) (31^M)).sum
    else 0).sum

theorem partial_cap (r : Nat) (hr : r ≤ 66) (caps : List Nat)
    (i : Nat) (hi : i < 30) (j col : Nat) (hc : col < 21) :
    partialRef 29 r caps i j col ≤ fieldBudget (binsD i) i

theorem read_partial (r : Nat) (hr : r ≤ 66) (caps : List Nat)
    (i : Nat) (hi : i < 30) (t : Nat) (ht : t < 168)
    (ok : fieldBudget (binsD i) i < 2^320) :
    fieldAt 320 (partialW 320 29 r caps i) t =
      partialRef 29 r caps i (t / 21) (t % 21)
~~~

## The invariant

Write F(k,l) for `falling k l`. For a successful small call
at M ≤ 29 the state (k,d,a,b) has positive d and b, M+k ≤ 29
and, simultaneously for all 0 ≤ l ≤ k,

    31^M · a · F(k,l) · 1024^l ≤ b · d^l.                  (1)

At k=0 only l=0 occurs. The initial numerator is F(r,M)
and denominator is 2048^M. Each factor of the numerator is
at most 66, and 31·66 = 2046 ≤ 2048. A decrement after r
is exhausted gives zero and preserves the bound.

Induct on remaining fuel in smallLoop. A recursive call requires
M+k < 29 and y·d > x·max(d,(k+1)·1024), with x and y the
code's numerator and denominator multipliers. Hence y is positive,
x ≤ y and x·(k+1)·1024 ≤ y·d. For the new l=0 apply the old
l=0 inequality and x ≤ y. For the new l+1 take the old l
inequality and multiply by x·(k+1)·1024, bounding this extra
factor on the right by y·d. This is precisely (1) at
(k+1,d,a·x,b·y) because F(k+1,l+1)=(k+1)·F(k,l), by induction
on l from the definition of falling. Stopping without an update
preserves every inequality. This proof uses no ordering of the
rates or monotonicity of their stopping indices.

For the levels loops fix the terminal (k,d,a,b). At level l
the evolving numerator A and denominator D satisfy D > 0 and

    A · b · d^l = D · a · choose(i+l,l) · F(k,l) · 1024^l.

Initially l=0. Each actual advance multiplies A by
(i+l+1)·(k−l)·1024 and D by (l+1)·d. Use
(l+1)·choose(i+l+1,l+1)=(i+l+1)·choose(i+l,l) and the
successor formula for F. Both loops advance only with l < k.
All early returns and fuel exhaustion therefore evaluate at
a valid l or pad with zeros.

Multiply the equality by 31^M and apply (1), cancelling b·d^l.
Thus 31^M·A ≤ D·choose(i+l,l). For a nonzero bin we have
i ≤ M. Consequently i+l ≤ M+k ≤ 29, so the binomial sum gives
choose(i+l,l) ≤ 2^29. With SCALE = 2^224 each rounded level is
at most ceildiv (2^253) (31^M). Indeed multiplying that integer
by D already dominates A·SCALE. The bound survives default zero,
bestZero lookup and each componentwise maximum in bestAt.

## From a level to one field

For M > 29 profilesFor is empty. For i > M the bin vanishes.
Else use bins_of_good with binsD_good. A successful outer look
selects a row from keyRows, and the inner look selects a count
from that row. Either miss returns zero. Thus maxCount bounds
every selected count. Each sum over 129 lows is bounded by
129 times the same product. Sum over the three keys and M to
obtain partial_cap. The fieldBudget check is independent of r,
caps and j. Apply partialW_eq and the existing packR theorem
`field` directly, bounding each index s by partial_cap at s/21
and s%21. This proves read_partial. Do not use packed_field,
which asks for a bound on the sum of all fields.

Replace the first conjunct of mainChk by the shared budget
lemma in the proof of term_eq. Use read_partial at
21·(h−min i CUT)+col. The rest of that proof and the
pointwise sum in mainH_eq are unchanged at q=29, r≤66.
For a block check only the sum of the rounded mainWord terms
needs computation. The width-325 addition bound from
ReaderFrontBlocks2752 is unchanged.

## Closed data check

Run `python3 -I -B docs/reduction/scripts/FrontCap2752.py DIR`.
Use the 155 exclusive front names of FullScope2752 sorted by
module. The pinned front.tsv contains name, blob, revision,
class, raw B, layout B and declaration count, tab-separated
with LF. Place those original files in DIR/src. The script
checks the 30 relevant blob IDs, parses the literal rows,
rejects duplicate keys and computes fieldBudget with integer
arithmetic. Report i, key count, budget, bit length and the
bit length with 30 substituted for 31, separated by spaces
with LF. SHA-256 of output
`ab8f6c98121144941a72969bd192de58e88ffc7d90a0bd0c2e431d7d7f055fe0`.

The largest budget is at i=29, below 0.546 times 2^320.
Replacing 31 by 30 would give a true but insufficient bound
of 321 bits at i=28 and 29. Each of the thirty closed budget
inequalities still needs a Lean proof on the integrated tables.
Use the same maxCount on decoded tables if their representation
changes. The new cost is those checks plus the generic argument.
Only a matched timing can establish savings after kernel caching.
