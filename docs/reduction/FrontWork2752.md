# Front routing work

Replay `python3 -I -B docs/reduction/scripts/FrontWork2752.py`.
The recurrence is [splitSum](FrontBuckets2752.md) with the route of
[FrontSlice](FrontSlice2752.md). The script reconstructs the Lean
subset order by sorting choices with the earliest arc as the most
significant bit. For each leaf the suffix search for a duplicate
stops at the next occurrence or at the end of the list. Then each
distinct key scans the leaf once. A test is one call to key equality,
irrespective of the comparison cost inside that call.

For all 352,211 records at depth 14 the two filters per split make
9,861,908 routing calls. Expanding the code afresh at each call
requires 58,756,432 digit steps. The leaves use 454,147 suffix tests
and 672,679 selection tests. Reducing depth to 12 raises the latter
two counts to 1,038,000 and 1,661,362. A positive stop parameter
stops at that many records. A negative one stops on a uniform key,
charging the additional equality probes separately. At depth 14 this
last variant still makes 9,649,272 routing calls, so target the
routing itself first.

## One partition per bit

Cache the code as a field on each entry. Split once by bit n using
a stable partition. The resulting depth-14 evaluation takes 2,098,444
digit steps and 4,930,954 bit tests with the original leaf counts.
These are operation counts in a strict evaluation with sharing.
Kernel reduction may share common expressions or recompute projections.
There is no timing or memory claim.

In Uniform2752FrontBuckets at bb4929fb3, with lawful equality on α,
define

```lean
def tag (code : α → Nat) (e : α × β) := (code e.1, e)

def scatter (n : Nat) : List (Nat × α × β) →
    List (Nat × α × β) × List (Nat × α × β)
  | [] => ([], [])
  | e :: es =>
    let out := scatter n es
    if e.1.testBit n then (e :: out.1, out.2) else (out.1, e :: out.2)

def routed (G : α → List β → Nat) : Nat → List (Nat × α × β) → Nat
  | 0, es => bucketSum (es.map Prod.snd) G
  | _+1, [] => 0
  | n+1, e :: es =>
    let out := scatter n (e :: es)
    routed G n out.1 + routed G n out.2

theorem routed_eq (G : α → List β → Nat) (code : α → Nat)
    (n : Nat) (E : List (α × β)) :
    routed G n (E.map (tag code)) = bucketSum E G
```

Induct on E to show scatter on tagged entries gives the pair of
tagged filtered lists for the predicate (code key).testBit n and
its complement. In the step case cons the same head on the same
side, so order and multiplicity agree. Induct on depth to identify
routed on tagged entries with splitSum for that predicate. At zero
the projection cancels tag. At successor on nonempty lists apply
the partition identity and both induction hypotheses. Finish with
splitSum_eq. This also proves collision safety and works without the
hash being injective. Combine with extra_stream to retain exactly
the previous prices, at zero incremental μG.

## Source baseline

Raw Lean bytes excluding lake globs, measured by git cat-file -s
on the modules added relative to cee444f0a, are 7,423 for the three
Window files at 22f61774b, 12,128 for the four Terminal files at
91e4dc739, 4,915 for the two Warm files at 81ec805f8 and 11,862
for the five Front files at bb4929fb3. These include the small
closed test. Independent transcriptions are excluded.
