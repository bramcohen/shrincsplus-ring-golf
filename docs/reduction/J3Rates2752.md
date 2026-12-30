# Exact rates for the interior bands at 2,752

Paper design for the rate side of J3. Base 542902f3b. The band6
references below are to bramcohen/opus-h1-band6 at 42d0f1a2ae.
Use [J3Rates2752.py](scripts/J3Rates2752.py) with python3 -B from this
repository. The default tests every 109th frozen band. Use `--pair 0 21`
or `--all` to choose a different scope.

**Proposed route.** Prove the fixed 44-slot computation of band6
InteriorSlotShared2752.py with its finish outputs. Make its packing
checks explicit. Replace the fee polynomial by six products at fixed
bit positions. Keep the root bracket test, the four column maxima and
the exact integer ceilings. No relaxed invoice or slack assumption
is needed. Send the result directly to matrixInputsWith.

## 1. Why share the computation within a band

There are 1,589,312 ordinary price calls. Even 1,041,457 distinct
calls at zero cache cost would only give a factor of 1.53 on that part.
The fee alone needs both initial operands through their sum and the
first two donors need them individually. In addition the rate state
depends on the triple bit. Avoid a large dictionary of price answers.

Instead share the graph of operations over all loads, with literal
coefficients for just 48 distinct tariffs. For one band the input is
j, triple, a function bias on 46 sites, a separate guard bias, and
the tariff for each slot 0 through 35. Bind each slot output once as a
function of this input. Name the packed words for each site and block,
each transported short sum, and each donor's six delayed maxima.
Compile the fixed graph once. Only the closed input varies per band.
To avoid making the normalization cost depend on the depth of a giant
expression, give the named words separate transparent definitions with
fully applied primitive Nat operations. Keep rate correctness lemmas
separate from the closed arithmetic check.

## 2. Six products replace the fee sum

For ordinary inputs v of length eight let x=v[6] and y=v[7].
[Price.price](../../src/Uniform2752InteriorBandPrice.lean) uses an
integer h0 before division by 12. In each merged tariff, each term of
h0 has the form

    m * v[i]^d * x^a * y^b,     i < 6,   d+a+b ≤ 4.

Here a,b count 6 and 7 in the top list. Assign the d=0 terms to group
0. Validate this shape from the original tariff. The degree codes

    e(d,a,b) = d + 11a + 15b

are all distinct on the 35 triples of total degree at most four.
This small check is independent of the tariff. Use B=2^208. Precompute
six constants by adding the following summand to C[i] for each term

    m d! a! b! (4−d−a−b)! B^(60−e(d,a,b)).

The runtime computes

    T = 1 + x B^11 + y B^15
    Z = sum over i<6 of C[i] * (T + v[i] B)^4
    R = (Z >> 12480) & (B−1)
    h = (R+287) div 288 + ((p+q) << 128)

where p,q here are the first two tariff operands after flooring at 32.

**Equality.** In the fourth power the coefficient of B^e is exactly
the corresponding monomial times 24 divided by the four factorials.
At degree 60 injectivity leaves precisely the matching term of C[i].
All coefficients are nonnegative. The sum of all coefficients in
the product sum is bounded by

    (sum of factorial-weighted m) * (1 + 3*65535)^4.

The script checks all 204 load and coverage inputs. The worst bound
has bit length 198. Hence every coefficient is below B and there is
no carry into the target digit. Thus R=24 h0 and the formula computes
the original h. This proof works by distributivity on finite sums.
For transcription, expand the fourth power once by the 35-term
multinomial identity, then extract a digit of a sum with the total
coefficient bound. Do not expand giant fourth powers symbolically
inside the per-load proofs.

For an exact fallback validate the sorted exponent triples and the
six sums over the tariff once. For any miss or any input outside
the validated range use Price.price. Equivalently the checked branch
may return none on a miss if the caller requires some for every band.

## 3. Columns and packing obligations

Repack each column at 160 bits per lane from its original width w.
For each original coefficient check that no bits lie above count*w.
Check each row's sum of coefficients times 65535 to the degree is
less than 2^w. All 48 layouts pass. The largest width is 157, the
largest count is 58. Consequently the original digit extraction
and the 160-bit version agree. Use the existing gap-free column
monomials on four inputs. Pad the list of rows by zeros to the
next power of two. Pairwise maximum may now use a spare top bit.

For two words a,b with digits below the guard g=2^(width−1), let
G be the word repeating g. Then t=(G+a−b) AND G selects a exactly
at digits where a≥b, since each digit before masking is in
[1,2g−1]. The mask t−(t>>(width−1)) is g−1 there and zero elsewhere.
XOR b with ((a XOR b) AND mask) to select the maximum in each digit.
This proves the halving comparisons for columns, transport rows and
donor vectors. Truncate or zero-pad to the stated digit count first.

Use band6 PriceFour.scale4_eq and RootFast.root_eq. A failed Newton
candidate must fall back to the exact root or fail the check.
Returning zero as in a timing probe is unsafe. The first two donor
ceilings are at most 2^25 since h ≥ (p+q) 2^128. Check that the other
eight rounded donors are below 2^31 before packing them at 32 bits.
An inexpensive sufficient test is

    250 * max(v) * scale ≤ (2^31−1) * 2^20.

If it fails, check the individual fields directly. The grouped
column inputs already give max(v) by three maxima. Compute the fee
as ceil(h/2^56). At each slot check fee < 2^95 and maximum < 2^17
for the 112-bit charge pair. The skipped slot has maximum 65536.
The charge maximum for ordinary slots uses the unmodified site
values, before the floor at 32. Keep a failure indicator distinct
from the payload. In particular a property about an aggregate
checksum cannot establish field bounds.

## 4. Slot graph proof

Induct over the 44 slots of [Rates.step](../../src/Uniform2752InteriorBandRates.lean).
At t the d words decode to exactly the first min(t,36) selected vectors,
and the charge words to all eight charges at each preceding slot.
Use a separate lemma for each of the following graph operations.

1. At ordinary site s of block b, set i=s−10 using signed arithmetic.
   Negative or unavailable source indices mean zero. The four short
   donors i,i−1,i−2,i−3 fall in at most two consecutive source blocks.
   For each donor multiply its last eight digits by the corresponding
   eight packed JN columns. Add the contributions by source block,
   keeping the resulting **vectors** X and Y. The four possible joint
   maxima are 0, max X, max Y and max(X+Y). Never add the separate
   maxima for the last case. Select using the active bits of the two
   source blocks. This is exactly the lag test in Rates.take.
2. For lag 14 through 19 compute each donor's six LN maxima once.
   They enter additively with their own source masks. The early
   contribution is d[i,0]+3 d[i,1]+d[i−1,1] with each donor enabled
   separately. For the guard use the five JG contributions at lags
   9 through 13, plus 3 d[35,0]+7 d[35,1] in the early term at s=44.
   Apply the block 11 masks separately to each source. These formulas
   expand [Transport.fast](../../src/Uniform2752InteriorBandTransport.lean).
3. The largest coefficient row sums in JN, JG and LN are 4040, 4040
   and 360. All transport sums are below (4040+6*360+15)*2^31.
   For a positive basic site let v be its full augmented rational,
   including e when s≥11, the initial extra **only at u=16** for
   s in 11 through 14, the direct allowance at offsets 10 through
   19, and another 2e only for the guard. Use offset
   ceil(2^25 v)+2^20−1. With integer transport T, the exact site is
   (T+offset)>>20 by the ceiling identity. If the basic site is zero
   return zero even if some augmentations are positive. A bound of
   256 on v follows from basic <128 on the grid, e≤28, extra ≤2
   and direct ≤36. Thus transport plus offset fits below 2^47.
   Build the eight flags simultaneously by multiplying each scalar
   contribution by the word whose 48-bit digits are its enable bits.
   After shifting right 20 mask to the low 28 bits of each digit.
   Check the eight sites below 2^16 with one repeated high-bit mask
   before using them in §2. All calls use s≤t+9 and source dates
   strictly below t. This also proves that a word shared by two slots
   of a block gives the same answer in the two prefixes.
4. Before j the two-site count is the count of positive basic sites.
   At count two the first two donors are 2^24 each. Otherwise the
   second is count times 2^25 with all others zero. The early charge
   is count times maximum shifted by 72. At j use the explicit skipped
   value. After j through slot 35 use §2 and §3 with inputs
   (a,b,k,max(j',k),…,max(c,d)) floored at 32 for ten consecutive
   sites (a,b,c,d,e',f,g,h',j',k). Take digitwise maxima of the
   eight donor vectors. For slots 36 through 43 use the same terminal
   fee as Rates.complete. For height above one and p=r/65536 positive,
   dividing the recurrence by p gives w'=p+2pw+w² from w=0,
   with final v=pw. Starting at w1=p the power-of-two denominator
   squares each step. At r=0 the reference gives zero. At height one
   use ceil(2^88 p). This finishes the induction.
5. Finish with the 176 arrival sites at flags 1,3,5,7, the 16 front
   components and the two guard values at flags 3,7. For a front
   read j+1 through j+9, or just j+1,j+2 for the triple, split at
   4 floor(j/4)+11 and take the ceilings of the maxima divided by 32.
   The latest requested site is at block offset 12, already computed
   by the fourth slot in the same block. If that slot would skip
   its ten-site calculation, keep the shared site definition available
   independently. Guard bias at j=27 includes direct allowance 17.
   Verify the 194 scalar outputs fit before packing at width 16.

The inductive interface is success implies equality of all decoded
fields to Rates.rates on bandRateInputs. Substitution in matrixInputsWith
then proves identical results and identical successful Option branches.
One can use a Prop-valued relation between the decoded words and the
reference prefix in the proof while the evaluator carries just Nat
words. Instantiate equalities for each fixed tariff separately. This
avoids reductions of the symbolic tariff definition on each band.

## 5. Resource projection and decision point

The source estimate for the 48 specialized sets is 893,316 hex-token
bytes for the six constants per set and at most 1,783,087 bytes for
the columns, allowing four bytes of overhead per number. The latter
counts even high zero padding. Replace the existing literal forms
where possible. Retaining both forms, proof syntax, imports and
transport proof data all cost extra. The 32 MiB limit applies to the
combined submission. No per-band digits are required for this route.

The timing evidence comes from the **shared circuit experiment** in
band6 docs/reduction/InteriorSlotCost2752.md. It is a probe using
nine coverages of q=21, e=4, u=16 and the ordinary branch. With
finish it measured 919, 571 and 252 ms at j=1,15,27 and peak RSS
769,232 KiB. These runs omit the full certificate and the new fee
implementation. Piecewise linear interpolation by j over the frozen
menu gives 1.558 thread-hours or 578 ms per band. Charging 919 ms
uniformly gives 2.48 thread-hours. Neither is an upper bound.

A factor of five on 7.20–10.00 rate hours requires 1.44–2.00 hours.
To reach the low end, net savings over the interpolated probe need
to be at least 7.56 percent. A separate band6 diagnostic spent 14.3
of 74.4 ms on fee charges at one slot. If the new products save
two thirds of that share of total time and guards cost five percent
of the original time, the projection is about 1.44 hours. That
scenario assumes the share transfers from the single-slot test,
including across loads. The six products involve roughly 13-kilobit
operands. Only a direct probe can tell whether this saves time.
The shared circuit is the first experiment even if direct fee sums win.

The matrix measurements supersede the original 1.8–3.6 thread-hour
estimate. Discard the resulting combined 3.39–5.19 hour projection.
[InteriorBandShardNotes2752 at 79242be266](https://github.com/bramcohen/shrincsplus-ring-golf/blob/79242be266/docs/reduction/InteriorBandShardNotes2752.md)
reports Lean kernel and elaboration measurements with cached law rows.
Applying those operator times to band 0 of (0,21) gives about 14.5 s
for its 79 calls. The mean is 122 calls. Extrapolating the band and
then scaling by the mean call count gives **39–60 thread-hours for
matrices alone** over 9,704 bands, before rates or the other checks.
This is an extrapolation from kernel probes. Timing large integer
products alone missed the cost of reducing the surrounding terms.

Benchmark the original and packed fee with identical lookup, guards
and finish at the three previous points, then a high-load layout and
a triple. Measure the cost of selecting the tariff as well as the
arithmetic. A successful probe must check all decoded coordinates
against a reference, including failure indicators. Do not substitute
a sum or hash equality for fieldwise equality.

## 6. Independent graph replay

[J3RatesGraph2752.py](scripts/J3RatesGraph2752.py) reads the JN, JG and
LN literals on main. It evaluates the packed graph from the basic sites,
direct allowances and tariffs. It compares every rate field with the
original Fold call. The two runs below matched all 90 sampled bands and
all 241 bands of (0,21), respectively.

```
python3 -I -B docs/reduction/scripts/J3RatesGraph2752.py
python3 -I -B docs/reduction/scripts/J3RatesGraph2752.py --pair 0 21
```

The `--all` option exercises all bands. Comparison covers each slot's
eight (fee, maximum) pairs, all arrivals, both front components per
flag and both guard values. The graph reuses the tariff inputs, basic
fractions and exact fallback root. It recomputes the controller,
transport, column reductions, ceilings, terminal charges and finish.
The separate J3Rates2752.py checks the fee identity before the ceiling.

## 7. Completed full comparisons

Both Python sweeps finished successfully on the frozen 542902f3b inputs.

* J3Rates2752.py --all compared the packed tariff calculation through
  all 9,704 bands. The 1,589,312 calls comprised 277,345 cache hits
  and 1,311,967 misses. The maximum donor was 29,619,015 and the
  maximum fee width was 89 bits.
* J3RatesGraph2752.py --all matched all 9,704 full reference vectors.
  Each comparison included 44 × 8 pairs, 4 × 44 arrivals, 8 front
  pairs and 2 guards, or 898 scalar fields per band.

These are exact comparisons on these inputs. They give neither a
general proof nor a Lean runtime estimate.
