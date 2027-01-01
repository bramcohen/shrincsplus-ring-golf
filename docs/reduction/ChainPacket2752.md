# One countdown for both Repair tariffs

The two costs in [Packet.cost](../../src/Uniform2754ChainRepairGapValues.lean)
share one age transition. In HighSource.OrbitLimits.Suffix.AnyCut.Forest
with the opens of that file, let j be the zero-based observation date,
a the release block and i its slot. Retain prepaid credit separately.

```lean
def remaining (a j : ℕ) := 4*a+14-j
def ceilingAt (l : ℕ) := if l = 0 then 1 else if l = 1 then 2 else if l = 2 then 4 else 8
def clippedPrice (l p : ℕ) := min (ceilingAt l) p
theorem remaining_next (a j : ℕ) : remaining a (j+1) = remaining a j - 1
theorem price_next (l p : ℕ) :
    clippedPrice (l-1) (clippedPrice l p) = clippedPrice (l-1) p
theorem released_fee (a i b c : ℕ) (d : ℤ) (hi : i < 4) (hc : c < 4) (hd : d ≠ 0) :
    GapReceipt.tagFee (4*b+c+1) (4*a+i+1) d =
      clippedPrice (remaining a (4*b+c)) (2 * priorFee d)
theorem released_tier (a i b c rad : ℕ) (m : Bool) (hc : c < 4) :
    tier b c (.released a i rad m) =
      clippedPrice (remaining a (4*b+c)) (if premium rad m = 4 then 8 else 2)
```

For the first theorem use truncated subtraction. For the second,
ceilingAt (l−1) ≤ ceilingAt l by cases on 0,1,2,3 or larger.
Use min_assoc and min_eq_left. Hence the stored state consists of
remaining and the **current** two clipped prices. Decrement and
clip again, with no need to recover the old offset magnitude for a
fixed release. A new release initializes at 14−i. A change of offset
requires recomputing its initial peak.

For released_fee use the baseFee and outerFee expansions proved
inside tierFee of Uniform2754ChainRepairGapFresh. The former is
2 for positive remaining and 1 otherwise. The latter is exactly
ceilingAt. Indeed the four cases are respectively b−a ≥ 4 or
b−a = 3 with c ≥ 2, then b−a = 3 with c = 1, then b−a = 3
with c = 0, then b−a ≤ 2. These equivalences follow by omega
and also handle future a. If |d| < 2 then |d|=1 by hd, so
priorFee is 1 and clipping the peak 2 equals baseFee. Otherwise
split priorFee into 2 or 4. At remaining zero both minima are 1,
and otherwise baseFee is 2. The hd premise is essential. At d=0
and remaining zero the original fee is 4. For released_tier expand
tier and split the premium test in the same four cases.

## Connection to Packet

```lean
def packetKey (j : ℕ) (d : ℤ) : Status → ℕ × ℕ
  | .pending => (1,1)
  | .centered => (2,2)
  | .released a _ rad m =>
    let l := remaining a j
    (clippedPrice l (2 * priorFee d),
      clippedPrice l (if premium rad m = 4 then 8 else 2))

theorem Packet.key (p : Packet k A w (4*b+c) M g d z) (hc : c < 4) (x : Fin n) :
    packetPrice (4*b+c) g d x = ((packetKey (4*b+c) (d x) (g x)).1 : ℚ) ∧
    tier b c (g x) = (packetKey (4*b+c) (d x) (g x)).2
```

Use the implicit variables of Packet.cost. Unfold packetPrice, tagRate,
live and free, then cases e : g x. Pending and centered are immediate.
For a release, (p.stage x).freed applied to e supplies hi and p.priced x
applied to e supplies hd. Substitute released_fee and released_tier.
Thus both sides of Packet.cost are unchanged. Rewrite pointwise in
Packet.moment under orderedCost and the three filters. No change to
the mass, credit, probability, support, uniqueness proof or bill,
hence 0 additional μG. Never use this pricing key to decide p.unique.

## Reproduction

[ChainPacket2752.py](scripts/ChainPacket2752.py) checks 44 dates,
all positive releases through the current date, Available radii and
marks with premium other than 2, and every nonzero offset in radius.
All 21,648 observations agree on both tariffs and satisfy the prepaid
inequality. There are 985 distinct (date,remaining,peak pair) records
and 89 without date. The entire future price sequences through expiry
give 77 distinct classes. At zero and one there is one class each, at
two there are four, and at 3 through 14 there are six each except
at 14 where the unmarked radius-four release is forbidden. Different
remaining times are distinguished by the first date paying (1,1).
These are domain counts before physical reachability, with no Lean
timing claim. SHA-256 of the eleven output lines is
`afb93c88f348ad6debd30c7865609be8e28b1eebe44bdde1288776331b1fb240`.
