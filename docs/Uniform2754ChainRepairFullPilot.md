# Packed history pilot

The full earlier side at length 7, rate 0.014, tilt 4.5 and zero surcharge passed four Lean kernel checks. Total CPU was **47.669 seconds** with peak **3.006 GiB**. Each check compares 16 sums of requested outputs against independently calculated scalar integers. Each sum corresponds to one group of up to 32 starts. Together the checks include all starts 1…2041. The empty start is separate.

| Last endpoint | CPU seconds | Peak GiB |
|---:|---:|---:|
| 512 | 6.480 | 0.94 |
| 1024 | 9.846 | 1.57 |
| 1536 | 14.062 | 2.27 |
| 2041 | 17.281 | 3.01 |

The [smaller schedule](Uniform2754ChainRepairFold.md) calls for 680 batches versus four measured. It has 857,428 padded tile visits, 21,105,692 packed updates and at most 3,380,964 packed outputs excluding roots. Counting every result at stride eight overcounts those using stride sixteen. Ratios to the pilot are respectively 170, 168, 259 and 231. Scaling the measured CPU by the batch and update ratios gives **2.25 and 3.43 CPU-hours**. These are planning estimates, with no guarantee on the full workload. They supersede the 1.4-hour estimate from the difference between two smaller tests, which omitted fixed costs and uneven batches.

## Method and limitations

Use base B = 2^576. Pack the 16 sums at successive powers of B and the 16 prices at powers of B^16. In their product, coefficient 17j is the desired diagonal for lane j. Add the rounding bias on the diagonal, shift, mask and gather with the geometric series in B^16. This shares the running sum over all 16 lanes. Splitting input literals into chunks of 32 records substantially reduced parsing time. The pilot uses fixed 80-bit price fractions and 448-bit cumulative fractions. Python checks the largest cross-product against B and checks each output sum fits.

This tests throughput only. Lean checks the packed computation on supplied inputs. Prove the packing identities, non-overflow, validity of tile prices, and correspondence to the physical recurrence before using the results. Literal source is still too large for production. Generate tile coefficients from relative displacement, span and group width instead. The [count](Uniform2754ChainRepairFullKeys.py) gives 361,120 full-group plus 309,076 last-group overlap keys before base factors, compared with 11,115,028 tile visits. This counts lookup keys. It does not account for deriving them in Lean.

## Reproduce from the rounded Cluster archive

```sh
for n in 512 1024 1536 2041
do
  python3 -B Uniform2754ChainRepairFullPilot.py /tmp/ageRound16 "$n" 16
  LEAN_RSS_LIMIT_KIB=11534336 bash alias29_test.sh "Uniform2754ChainRepairFullPilot16N$n"
done
python3 -B Uniform2754ChainRepairFullCount.py
python3 -B Uniform2754ChainRepairFullKeys.py
```

The [metrics](Uniform2754ChainRepairFullPilotMetrics.jsonl) contain hashes and peak memory. Generated benchmark files stay out of the submission.

