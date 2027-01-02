# Share an offer schedule across k and split totals

Trade PO on top of ReaderWidth2752, spend 0 μG, reserve
18000 B and treat as high proof and implementation risk.
Replace 89283 offer-list constructions by 16439 schedules
and one small projection for each original offer. Keep each
original address, ceiling, scalar price and term multiplicity.

## Interface at 3390f1aff

Use the namespace and opens of
Uniform2754.ChainDetailed.Product.CellCommon.

```lean
def offerClass (j : ℕ) : ℕ :=
  if j = 2 then 1 else if 5 ≤ j ∧ j ≤ 9 then 5 else j

theorem offerProjection (q u j : ℕ) (hq : 9 ≤ q) (hj : j ≤ 10)
    (rad : ℕ → ℕ → ℕ → ℕ) (quota : ℕ → List (ℕ × ℕ × ℕ))
    (s : Mix.State) (hs : supportedB q j s = true) :
    let K := s.k + s.x + s.y
    let r : Mix.State := ⟨0, K, 0, s.h, s.w⟩
    (rawOffers q u rad quota j s).2 =
      (rawOffers q u rad quota (offerClass j) r).2.filter
        (fun tm => decide (s.k + tm.1 ≤ 8))
```

The representative is only a parameter to rawOffers. It need
not satisfy supportedB, for example at block zero. Never use
it as the successor state, a metadata witness or a bank address.

## Proof and construction

Write d = s.x+s.y, K = s.k+d, h = s.h, w = s.w,
n = q−K−h. Support gives K+h+w ≤ 9 ≤ q. The selection
polynomial and denominator depend on q,u,K,h,w and only on
the class of j. Indeed alphaOf is identical within each of
1 and 2, and 5 through 9. The chord flag 3 ≤ j ≤ 9 and
quota flag j = 3 are also constant on classes. Keep 4 and 10
in their own classes. At 3 the quota address is min q (K+h+w+t).

Enumerate the common polynomial by t and its nonzero coefficient z,
and l from 0 through h. Put m = t+l. In the representative the
discard predicate reduces to

    m > 4 or K+h+t > 9.

The actual predicate has one more alternative, s.k + m > 8.
Whenever the representative keeps the pair, it satisfies

    s.k + m ≤ K + m ≤ K + h + t ≤ 9.

Consequently the extra discard occurs exactly when d = 0 and
K+m = 9. In that case l = h. In particular the common list
alone is insufficient. For q = 9, u = 16, j = 5, K = 8, h = w = 0
and t = 1, l = 0 the term is discarded at k = 8, d = 0 but
survives at k = 7, d = 1. Both states are supported.

For a retained pair, maxW = 9−K−m is common and all raw,
chord and quota operations coincide, including the special
roles for (1,0). Every emitted term has first component m.
Induct on the two folds in order with the invariant that the
actual reversed accumulator is the filtered representative
accumulator and t is the same. A zero coefficient or common
discard emits nothing. An extra discard filters out the entire
new block. Otherwise filter retains every new term. Filtering
commutes with the final reversal, proving offerProjection.

To handle the first projection too, store for each m the sum
D(m) of z · choose(h,l) · 400^l · 111^(h−l) over the common
discards at m. Also store E, the same sum over representative
survivors with K+m = 9. Accumulate E before any zero weight
filters. In the same induction the actual drop accumulator is

    ∑ m, D(m) · rad j s.k m
      + (if d = 0 then E · rad j s.k (9−K) else 0).

The update follows by distributivity and the exceptional-case
test just proved. These are finite sums over visited m. The
identity 4^l · 100^(h−(h−l)) = 400^l uses l ≤ h. For j ≤ 10,
244−(40+12(10−j)+80) = 4+12j. Thus compute pay by multiplying
the displayed accumulator by 40^n · 111^(2d), then taking one
ceiling over selDen · 100^h · 39^n · 100^(2d) · 2^(4+12j).
Use the actual j and k for the radius, even when the class
representative differs. The class may share the schedule and
the two factors 40^n and selDen · 100^h · 39^n. It cannot
in general share pay.

Store two list variants only if necessary. The d = 0 variant
drops m = 9−K. For d > 0 retain the entire representative
list. Merging already-rounded terms as in Fuse is compatible
because the merge key includes m. Always validate original
lookups and support against the actual state. For memory,
cache class 5 only for stages 9 through 5 of the same q,u.
If sliced builds force recomputation, reprice using the actual
number of schedules.

## Replay

Run `python3 -I -B docs/reduction/scripts/ReaderOffer2752.py --bench`.
The script compares each pay and ordered unmerged list directly
to WorkerThreeColumns at all PW inputs. The ordered record digest
is `1e9c0db829352ae54f90451923b4fda7e9b6d8dc8fd59f6263095c4dc2c389ee`.
All 89283 passed. This is a replay of the replaced component,
not a new Lean validation. It uses the same 33 cells and width
sharing at j ≥ 5.

|Work|Original|Shared|
|---|---:|---:|
|Schedule constructions|89283|16439|
|Polynomial and l pairs before zero filtering|3347222|766591|
|Unmerged emitted terms constructed|1489078|421198|

There are still 1033798 scalar radius reads in the projection.
Do not reduce the weighted-term count from PW. Two Python CPU
runs took 1.4586 and 1.4349 s before, 0.6487 and 0.6583 s after,
with inputs loaded. This is only a small part of Python replay.
PB assumes a much larger share in Lean. Its corrected offer
component is (33/32) · 55749.16 · 89283/(4 · 376365) =
3409.59 CPU s. If the cost halves, the central PW sensitivity
moves from 32512.41 to 30807.62 CPU s before new overhead.
If the offer share is one fifth of that assumed, credit only
340.96 s for the same halving. Keep measured savings at zero
until a queue comparison.
