# Section six kernel priorities for named numeric decisions

See [kernel pass](LowBillKernelPass2752.md) for the per-rank Lean 4.33.1 evaluation plan, literal screen and replay accounting.

These are **estimates of relative priority**, not timings of the
individual proofs. They cover existing named closed decisions with
historical evidence in ResourceLedger H groups 4–6 and the eleven
LateDirectRateCache donor modules. They do not establish reachability
in a final certificate. The frozen S window does not contain the
LateDirectPool modules. Untimed modules, future replacement checks,
ordinary tactic proofs, import costs as independent jobs and data
definitions without a named check are outside the ranking. Prices
below are conditional on keeping these donors.

## Reproduction and limits

Use ResourceHistory2752.py and ResourceSamples2752.py at dd87168cb,
queue builds and S sizes as in the ledger, with --cpu. Keep stderr
lines beginning with 4., 5. or 6. in their original order. Equivalently
restrict inventory to these groups and omit its second pass over S
since that adds only other groups. The observed history now has 707
completed jobs before the cutoff and the same group elapsed totals.
The 266 lines have SHA256
39ee5b4c51539807bc2cb2e8fc32811c47c142a94e9fe6a6fd627a56244c6e62.
Pass that file to python3 -I -B docs/reduction/scripts/LowBillKernel2752.py.
Report SHA256 8a4f3f1c8cbebfeabd78eb24fa5d6bc2451639fd2cac83c125c3325d37fbf330.

Take user seconds on the least elapsed successful source match as
a proxy for kernel work. For the eleven late donors only elapsed
seconds were available. These can include substantial contention.
Allocate each module's entire proxy to its named theorem/lemma
decide +kernel sites. Use equal shares except for short sets by
list count, interleaves by slice length, prefixes by column count
and pools by interpolating the single family-five false/false pilots
at d=0,10,28 (8.71,9.00,18.5 s). Normalize within each module.
This last shape is weak, extrapolates across families and treats
both input flags equally even at degenerate degrees. The output
also ranks each evidence class separately. It identifies 2061
possible sites in 106 modules. The ranking can overcharge small
proofs, large literals and elaboration. Require per-declaration
profiles on the actual chosen suppliers before substituting costs.

## Top thirty

Names S, I and A expand to Uniform2752InteriorBandSieveShortData,
Uniform2752InteriorBandSieveSetsData and Uniform2752RetainedFrontAgg.
P means LateDirectPool. A pair F,T lists false then true, including
both output tests inside each declaration. Every number is the
estimated seconds **per** declaration in that row.

| Rank | Module | Declaration | s | Cause and replacement |
|---|---|---|---:|---|
| 1 | S | c5 | 71.185 | chains K1 |
| 2 | S | c3 | 33.879 | chains K1 |
| 3 | A0 | agg1 | 28.070 | tree K2 |
| 4–5 | P4 | sum4_28_F,T | 27.603 | powers K3 |
| 6–7 | P4 | sum4_27_F,T | 26.815 | powers K3 |
| 8–9 | P4 | sum4_26_F,T | 26.028 | powers K3 |
| 10–11 | P4 | sum4_25_F,T | 25.240 | powers K3 |
| 12–13 | P4 | sum4_24_F,T | 24.453 | powers K3 |
| 14–15 | P4 | sum4_23_F,T | 23.665 | powers K3 |
| 16–17 | P4 | sum4_22_F,T | 22.878 | powers K3 |
| 18 | S | c4 | 22.437 | chains K1 |
| 19–20 | P4 | sum4_21_F,T | 22.090 | powers K3 |
| 21–23 | I1 | il15, il28, il7 | 22.017 | profiles K4 |
| 24–25 | P5 | sum5_28_F,T | 21.443 | powers K3 |
| 26–27 | P4 | sum4_20_F,T | 21.303 | powers K3 |
| 28–30 | I3 | il16, il22, il8 | 20.948 | profiles K4 |

The hot recursion here is structural. No evidence requires a
well-founded recursion workaround. Use generic inductive correctness
lemmas, then closed Nat decisions with structural fuel. No compiler
evaluation, new kernel primitive or unchecked cast is needed.

## K1 · filter while constructing the chain

In SieveChains, chainsA creates lists even for rejected suffixes,
repeatedly maps cons, then chunkA traverses the lists again for
gapA. Carry the prefix in a Nat by appending a seven-bit digit
j+1 at the low end, initially zero. Carry last1, prior1, zero and
acc unchanged from chainsA. Fields of arcsL fit eight bits each.
Prepack the 69 rows, deriving each field by shift and mask, with
the original default off range. Prove the lookup table once by
checking the finite index range and the lengths.

Emit the prefix at entry exactly if acc + (128−hiOfA last1) ≤36.
Then scan eligible children in the old order with the old stop
condition and fuel. At remaining depth zero only test emission.
The invariant is that acc is the sum of the truncated gaps already
charged and hiOfA last1 is the next gap's left endpoint. Expanding
gapA one step proves preservation including overlaps. The empty
suffix contributes exactly the displayed final gap. Induct on
depth and then scan fuel, distributing filter across append. This
proves ordered equality with chunkA after the first admission test.
Reading residues modulo 128 and prepending reconstructs the path
since each digit is in 1…69. Preserve the original literal interface
by decoding only accepted entries. Compare once per chunk.

## K2 · use a histogram equality in rhs_eq

The agg1 decision runs AT.add along paths for each input, reconstructs
tree nodes and compares the resulting tree. The consumer only needs
acc_sum for arbitrary M. Keep the group-range check in aggOK.
For xsOf 1 and AW1.wl independently check all keys below 2991 and
the sum of weights below R=2^40. Compare

    H(xs) = sum over (k,w) in xs of w << (40*k).

By induction on the list, regroup as a sum over keys with digits
equal to the sum of weights at the key. Each is below R by the
total check. Division by R^k and remainder modulo R then give
equal digits. Multiply each digit by M k and sum, proving exactly
the equality used at acc_sum in rhs_eq. Replace that hypothesis,
not the stronger tree identity. Range or weight failure retains
the old path. To avoid repeatedly copying the high end, sum a
balanced tree of contributions or small runs relative to their
minimum key and shift each run once. For the latter, distribution
of the common power gives H without an ordering assumption.
AW1 has 1558 leaves and total bit length 34 for the sum of weights.
Input-side checks and the measured crossover remain open.

## K3 · share the four powers before applying the moment method

In Sums.expand let n=seats i and P=sumOffers at false. For every
listed degree d≥20 the four powers have exponents d−n−2j,
j=0,…,3. Compute P^(d−n−6) once and multiply successively by P²
three times. Induction on the three steps by pow_add yields the
four powers in reverse order, including P=0. Multiply by the
existing fall factors. The true offer in payZ when i=false remains
separate. Represent signed tariff coefficients as a sign bit and
Nat magnitude. Multiply signs by xor and add same signs directly.
For opposite signs subtract the smaller magnitude from the larger
and use the latter sign, normalizing zero. The Int denotation follows
by the two comparison cases. Thus all closed multiplications and
subtractions are Nat operations. Combine with LateMoments2752
and T5, or use before the original geometric fold. Charge no
geometric or final extraction saving here. Avoid W21.60 overlap
if its actual tariff already shares powers.

## K4 · compute five image populations in one word

The il checks unfold interleave, profileA, five interval unions and
twelve swarUp levels per union. Keep the existing interleave check.
For each interval concatenate the five residue blocks in fields
of 2064 bits, taking the low 2050 bits first. OR over intervals.
Disjoint bit positions give the five imagesFast input words. Apply
lvl with w=1,2,4,8 and mask repeating w ones then w zeros over
10320 bits. By induction each 2w-bit cell contains the sum of the
two adjacent w-bit counts and cannot carry. The masked shift does
not read beyond the pair. Each image now occupies 129 digits of
base B=65536. Multiply once by (B^129−1)/(B−1). The coefficient
at 129i+128 sums precisely the 129 digits of image i. Every
coefficient is at most 129·16, so extracting these five digits
is exact. Use images_fast or popc_swar to rewrite the old result.
Neither list order nor column membership changes.

Run python3 -I -B docs/reduction/scripts/LowBillKernelPilot2752.py.
SHA256 65025df2d045b6e445c850847c27d53c003f910112aaaa731576eb551b782450.
The arithmetic replay visited 235323 nodes, matched 42806 ordered
short sets, checked the five counts against ordinary bit counts
and matched all six interleaved data modules. It tests the early
filter and packed counts, not the prospective packed arc reader.

## Conditional options

Use only the ranked sites. As sensitivities on a single donor pass
reserve reductions of 25% of 127.501, 20% of 28.07, 10% of
483.036 and 20% of 128.895 respectively, rounded toward zero.
Treat these as CPU seconds only under the user/elapsed proxies
above. Do not double them without a separate replay measurement.
Zero credit against a parent missing that work. In particular
the G5 dense advance excludes sieve generation and G4 direct
excludes front proof setup. All byte figures are proof allowances.

| Parent and key | Stage | Owner | Evidence | ΔμG | ΔB | Δ CPU s |
|---|---:|---|---|---:|---:|---:|
| 11.6.4 W17.K1 | 3 | astra-w17 | LowBillKernel2752 chains | 0 | +18000 | −31.875 |
| 11.6.3 W17.K2 | 3 | astra-w17 | LowBillKernel2752 histogram | 0 | +16000 | −5.614 |
| 11.6.5 W17.K3 | 3 | astra-w17 | LowBillKernel2752 powers | 0 | +11000 | −48.303 |
| 11.6.4 W17.K4 | 3 | astra-w17 | LowBillKernel2752 five counts | 0 | +19000 | −25.779 |
