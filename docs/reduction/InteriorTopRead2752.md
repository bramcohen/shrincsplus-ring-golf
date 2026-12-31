# Read just the over component in block zero

Apply only to the last step of the descending fold in
Uniform2752InteriorBandValue. This is incremental to the dense scalar
T10 and InteriorSingleTag2752 scenario. No new rounding.

    def overOnly (l r : Vec) (row : List Entry) : Nat :=
      row.foldl (fun s e =>
        let x := at0 l e.h
        let y := at0 r e.h
        s + e.a*x.2 + e.b*y.2 + e.x*x.1 + e.y*y.1) 0

    theorem top_read (l r : Vec) (row : List Entry)
        (h : ∀ e ∈ row, e.t = 0 ∧ e.z = 0) :
        overOnly l r row = (advRow l r row).2

Induct over consumed entries with equality of the partial scalar
and the second accumulator. The two maximum terms vanish by h and
the other four products are exactly the second increment. For the
first cap only x,y survive. For general caps skip a pair when its
tag is absent as below.

Only flag zero is requested and present at block zero. If first,
use this projection for each term of mixRow. Induct on the list
of alternatives with the second accumulator, keeping the original
key on every term. Apply cdiv to the result with den times front.
Otherwise apply cdiv with den to the projected plain answer.
Preserve the check for no remaining changes, which depends only
on keys. No later flag reads the first coordinate. The outer zip
can stop after q+1 rows since initialOk_spec and binomial in
Uniform2752InteriorBandEnds give zero for c>q by choose_eq_zero_of_lt.
For the prefix, map, rounded, and the mix at c access only row c.
Keep row indices and zero defaults, including on truncated lists.
This proves equality of the Option result with the same shape checks.

## Support on this book

For t=0,…,3 we have u·2^t ≤512. Rates.basic and site thus give
zero arrivals, so no forced variant is generated here. A free
variant changes the mask charge only. With empty support, force
zero, small=5 and k=29, tail visits only m=0 and c<29, so tailCell
returns the empty list. This proves h via coreParts and gather.

Core.cell also visits only m=0. Before clipping, exit r satisfies
max(0,c−hi) ≤ r ≤ min(c,18). Tag one means lo=0 or c−r>lo.
For h<7 there is at most one r=h. For h=7 intersect the interval
with [7,18] and test the two endpoints for the possible tags.
The tag predicate is monotone in r, so the endpoints suffice
when the intersection is nonempty. Adding entries with the same h
preserves every absent tag's two zero coefficients. In particular
one must allow both tags at h=7. Use these conditions on generated
inputs or fall back to the ordinary fold.

## Count

Run python3 -I -B docs/reduction/scripts/InteriorTopRead2752.py.
Stdout SHA256 8beb05463fc89153c45416552aef5a7d2c323dbbbcc9b4c3d3f0e1d98c7190e4.
The dense model has 14428 top advances costing 14157452 products
including mix. Just projecting and cutting the rows gives 7333621.
For j<4, keep only actual keys at mix and advance. Each day in
the window has a free key and has a forced key exactly when
u·2^t>1024. With the plain key this gives 13264 advances across
all cases including j≥4, also the 5925+7339 in InteriorCheap.
The surviving 259445 rows have 1036335 empty positions, 983322
single-tag and 55903 dual-tag. The cost with mix is 2268151
products. Retain all T10 and ST dispatch charges and reserve two
more product equivalents per surviving row for indexing. At 10 μs
per two-pass product the saving is 113.70411 CPU s. Reprice if
already sparse. No credit against a packed supplier or a parent
already dropping absent keys. Allow 6000 B each for projection,
support and integration. Timing, structure checks and Lean are open.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.4 W17.TR | 3 | astra-w17 | InteriorTopRead2752 after ST, high uncertainty | 0 | +18000 | −113.70411 |
