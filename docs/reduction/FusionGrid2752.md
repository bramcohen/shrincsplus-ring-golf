# A degree-28-only Fusion grid

Use this only for the second projection at ChainRimAccepted.finalPrice.
The selected supplier must provide the following in the Fusion namespace.

~~~lean
theorem projected28 (early : EarlyChain 28 1280 Early28.grid out28)
    (late : LateChains 28 864 Early28.grid) :
    ∀ c h, c < 6 → c+h ≤ 28 →
      numerator c h = (get (lookup candidate78 c) h : ℤ)
~~~

This follows by applying checked28 to early, late and the four
arguments. ChainRimBridge.priceEq then supplies finalPrice at unchanged
cost, zero μG. There is no MixedUpper conclusion. Verify all roots
before replacing the conjunction.

Use the original support lists and regenerate the nine sets of
Trim checks with degree 28, widths 864 late and 1280 early. Late
targets use Cap.lookup 3 28 at each of the eight active cuts,
and the early target is out28. The late input becomes trim 28.
The Direct.pair and append proofs are polymorphic in these parameters.
Retain pass including fits and quiet. Fall back to skip zero when
quiet fails. Reprove every pass and cell equality at the new
parameters. Success of the degree-34 checks implies no such result.

For cuts (i,j) in sorted order use row number
(j(j+1)/2+i) · 29 + c. Keep 29 rows including empty placeholders
for each pair. Take at most 29−c−Adaptive.loss(i,j) entries,
saturating at zero. On every demanded late cell the bound
c+h+loss ≤ 28 implies h is in this prefix. Lookup on the
rest returns zero. This is an admissible target for the late
equalities. The early proof uses this very same changed grid,
so still requires fresh checks. RadiusChains permits an arbitrary
intermediate grid. Bind Early28.grid to this proposal and retain
checked28. For a fallback keep all entries.

For retained x at c,h divide by (1020 · 32400)^(n−c−h).
The script checks exact divisibility of every cell. Store the
quotient as a one-byte length then big-endian magnitude. Pad
each row to a multiple of four bytes, use Python's b85 alphabet
and stop after the prescribed count. Multiplying by the factor
recovers each original value. No decoder is trusted by the
proposed independent equality checks. All 3480 degree-28 cells
also equal the corresponding degree-34 cells divided by
(1020 · 32400)^6. The candidate payloads in bytes are

| Degree | Full | Radius prefix |
|---|---:|---:|
| 34 | 524655 | 428250 |
| 28 | 300860 | 235505 |

From the first private grid row through the line before pageSource
there are 1203917 B in the Early34 input. To test a conservative
overlap scenario reserve 409411 B for S8 and the entire remainder
909000 − 512274 of SS2 after its block assignment from RimTrimFold.
Allow another 55000 B for decoder, syntax and proof changes.
This leaves 107275 raw B or 73987 transferred B in the prefix case,
41920 raw B or 28912 transferred B in the full case. Count neither
Fresh28 removal nor other reductions again. No CPU measurement or
saving claimed. This is an alternative inside the Fusion ceiling,
not an additional cut.

Run [FusionGrid2752.py](scripts/FusionGrid2752.py) via python3 -I -B
with a directory containing the two source files without .lean
suffix, Uniform2754RimArithmeticEndIntervalFresh28 at 315d20a4c
and Uniform2754RimArithmeticFusionEarly34DataClosed2752 at d4b7c89d3.
