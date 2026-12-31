# Direct strict replay of the 75 interior pairs

This supplies the numerical comparisons of §6.2.3.2 in
[LowBillCensus](LowBillCensus2752.md). Use matrixKernel of
InteriorBandInputs2752 at 415c12ba0 with Cheap.terminal(g,False)
at **both** guards. The reference calculation uses Fold.value
without affine entry approximation. It checks the ceilings of
[JointClosure §4.4](InteriorJointClosure2752.md) directly.
No comparison with an affine operator is required.

## Reference calculation

Run in a temporary directory for output, keeping the source checkout
fixed. Use Python 3.11 or newer with assertions enabled. The driver
accepts individual loads as positional arguments for partial replay.
For the full check use

    python3 -I -B docs/reduction/scripts/InteriorStrictPairs2752.py > "$out"
    python3 -I -B docs/reduction/scripts/InteriorStrictPairs2752.py --check "$out"

where out is an unused temporary filename. The [driver](scripts/InteriorStrictPairs2752.py)
reads selected from the reviewed base-six plan, checking the plan
hash. For each width and load it visits each branch and each date
in dates, then the listed menu entries below q followed by q.
They are strictly increasing, so the predecessor variable reset at
the start of each date and branch is exactly previous. Thus the
sum is pairY, with no duplicates even when two bands have equal
value. The first active basic slot is 7−k, which follows by comparing
16·2^k·2^s to 1024. In particular the triple dates begin at 5−k.

## Relating the two recipes

Here are the intermediate identifications needed when installing
the calculation. All modules with short Lean names below have
prefix Uniform2752InteriorBand. Take the shared coverage, tariff,
transport, first grid and word profile data of InteriorBandInputs
as inputs. These identifications concern the reference formula,
not a kernel validation of the data tables.

1. Induct through the 44 sites using the prefix invariant of
   [InteriorRateCertificates](InteriorRateCertificates2752.md).
   The basic hit count is ceil(u·2^s/2049)−floor(2^s/2049).
   Positive sites add the exit count from 11 onward, the extra
   two at 11..14 for width 16, the direct allowance at lags
   10..19 and two more exit counts on guard calls. The terminal
   and ordinary transport rows use lag 9 or zero followed by lags
   10..19. The first-date front has offsets 1..9 or 1..2, so
   suppressing the direct allowance there changes nothing. The
   per-call selection prefix suffices since nonzero ordinary lags
   start at 10 and each per window ends at or before t+9. For
   arrivals and guards the complete list is available. At j use
   eight unit charges and zero vectors.
2. In tariff pricing, collecting equal fee monomials preserves
   their sum by distributivity. Deleting a coefficientwise dominated
   column candidate preserves its maximum at nonnegative inputs.
   Evaluating a packed column has no carry since every input is
   ≤65536 and the shift uses the bit length of the largest row
   evaluated at this bound. The four grouped maxima and the
   integer-root search therefore give the same scale irrespective
   of row order. The direct components use the fee denominator
   before its last ceiling. See [TariffKeys](InteriorTariffKeys2752.md)
   for distinct emitted keys and the late recurrence.
3. At block b use book 0,1,2,3 respectively on 0,1,2..7,8..10.
   Encode a forced day i as i+1, absence as zero. The low mask bits
   index slots in ascending order. Successive doubling of products
   by appending the charged half gives the binary mask order.
   The clearBit routine duplicates the first half of each run of
   size twice the freed bit. This exactly clears one bit in the
   fee index. It does not change the raw mask used in the split.
   [EntryChecks](InteriorEntryChecks2752.md) supplies the carry,
   divisor, index and scaling facts. Tail grouping before evaluation
   at P−32i commutes with evaluation by linearity in each coefficient.
   Gathering entries by destination preserves both sums in advRow.
4. First terms use Cheap.blend, with the full ordinary grid at
   min(first,2) and first=max(0,7−k−j−1). The triple branch uses
   the rounded third falling power and the two multiplicities of
   EarlySieve.upper, including zero when the rate is below three.
   In wmix an amount at zero-based age z contributes 2^(7−d)
   times itself to each free d=1..z+1, and 2^(5−z) times itself
   both to unchanged and to arrival z+1. The leading amount goes
   entirely to unchanged at factor 128. The result is the same
   thirteen weights as blend. The extra compressed row maximizes
   each weight separately over counts K through min(before,28).
5. Start the reverse induction with [StrictGuard](InteriorStrictGuard2752.md).
   At flag f take children 2f and 2f+1 modulo eight with missing
   right defaulting to left. Entries a,b,t apply to the two child
   coordinates separately and x,y,z use the full child coordinate
   for both results. This is advRow. Pending changes use the plain
   matrix on the changed continuation. Each local d names exactly
   one physical date, distinct from all pending dates, and d+6
   is disjoint from the free keys. Hence lookup in the list agrees
   with dictionary lookup. The set of forced keys is flag independent
   by Positive.live. At the first block add the unchanged key zero,
   mix before rounding and divide by DEN times 2^231. All other
   rounds divide by DEN = 14! · 2^416 · (2^88)^4. No change remains
   after passing j, so the success branch of value applies. Finally
   take the second coordinate at flag zero and sum against
   choose(q,c)(u−1)^(q−c) for c≤q, zero otherwise, across 29 rows.

## Integer test

For each output line q,u,n,Y,t, n counts evaluated cases and Y is
their unweighted sum. Use the width weight W=A/B of InteriorFoldRows.
Early.weights uses the three coefficients of (960+32X)(312+100X)
times 2^18, the pooled coefficient at q divided by 2^200,
the width unit cap and the conversion 10^6 · 2^20. This includes
the unit cap exactly once. For D=B u^q 2^200 the test is

    (t−1)D < A Y ≤ t D ≤ cs75(k,q) D.

The lower comparison uses signed integers. The upper gives the
exactPair inequality of Uniform2752InteriorParamJoint at 5efba78c4
since D>0. Each checked pair is removed from the expected case
counts. Repetition fails at lookup and a missing pair leaves the
dictionary nonempty. This is a direct computation of the numerical
rows. The source checks for the shared inputs and the physical
comparison remain separate obligations.

## Result

All 9704 cases and all 75 integer comparisons passed. The output
file with ASCII LF terminations had SHA256
ce8488858398eb36a6045deec279dd344e43c2eaa538024ea4dd64dc29e32b0e.

| Width | Sum of strict ceilings | Published sum |
|---|---:|---:|
| 16 | 1632349020 | 1632531462 |
| 32 | 560424613 | 560484232 |
| 64 | 27748856 | 27752549 |
| Total | 2220522489 | 2220768243 |

The difference is 245754 ticks before the handoff. In particular
257 · 2220522489 = 570674279673 ≤ 572283269120. The guard spill
is outside this comparison. No credit for a lower total is
needed to retain the published pair allowances.
