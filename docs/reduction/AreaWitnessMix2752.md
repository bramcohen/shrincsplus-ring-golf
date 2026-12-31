# Spend spare source on the costly area witnesses

Use AreaOutput2752 on the Variable 150 partition in
AreaVariableWidth2752. The 1000 sweeps have 243300 requested
entries on the two sides in all. Choose storage mode independently
per sweep, always supplying exactly the same List Nat to the same
Sweep.check theorem. A changed list in either mode would have to
pass that full comparison. All final lane and dot checks remain.

## Pricing and choice

For a sweep containing blocks anchored at y let T=min(N,y+D).
Generation takes T scalar rows per anchor. Each row e<T needs
min(e,g+2 lowbit(e)) reads, also valid for e=0. Sum the costs
from AreaOutput2752 at 5 μs per row and 0.5 μs per read.
For packed storage use 83 μs per output, slightly above
20 seconds divided by 243300 entries. The packing length uses
the sum of the bit lengths plus seven per entry, rounded up to
whole bytes, then rounded up after multiplying by 5/4.
The replay verifies every magnitude is positive. Thus reversing
within the group cannot remove high zero codes or change its
bit count.

Sort whole sweeps by decreasing positive time saved per byte.
Scan in this order taking each that fits. The list order of
the driver breaks any remaining ties stably after its tuple
comparison. Inductively the amount left is nonnegative, and
replacing one producer changes only its own cost. This gives
feasible examples, without an optimality claim. Allow 95000 B
for the generator, 40000 B for the decoder and 5000 B for the
selection and framing. Only the packed payload is additional.

Run the compiler command in AreaOutput2752, then

    python3 -I -B docs/reduction/scripts/AreaWitnessMix2752.py "$tmp/area"

Output SHA256
`12e41479f6ad1e829008e769dcfcaf773cc53b5e2733b635dab76ed29ccc575f`.
The all-generated time in this model before rounding is
475.46268 s. Packing up to 512000 B takes 541 sweeps, including
258 at L=7 or 8, saving 302.815 s for 511724 B plus the extra
45000 B overhead compared with generating everything.

## Census alternatives

| Source ID | Time ID | Packed limit B | Stage | Owner | Evidence | Δ μG | Δ B | Δ s |
|---|---|---:|---:|---|---|---:|---:|---:|
| 10.7.6.2 | 11.5.6.2 | 128000 | 3 | astra-w17 | AreaWitnessMix2752 | 0 | −2641138 | +338.702 |
| 10.7.6.2 | 11.5.6.2 | 256000 | 3 | astra-w17 | AreaWitnessMix2752 | 0 | −2513075 | +272.522 |
| 10.7.6.2 | 11.5.6.2 | 512000 | 3 | astra-w17 | AreaWitnessMix2752 | 0 | −2257115 | +172.648 |
| 10.7.6.2 | 11.5.6.2 | 1024000 | 3 | astra-w17 | AreaWitnessMix2752 | 0 | −1745020 | +55.446 |

The baseline is the same 2908839 B decimal payload as in
AreaOutput2752, outside S. Take at most one row here or one
there. The 512000 option leaves 651724 B of witness cost,
before any shared proof modules or packaging. Medium proof
risk, high timing risk. The rates are assumptions for the
future Lean implementation, not measurements.
