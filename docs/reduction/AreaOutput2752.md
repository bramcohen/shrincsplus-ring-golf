# Size of the missing area supplier and two smaller witnesses

For the mixed 60-lane supplier use the two lists at each group
in generators/AreaForward/side_gen.py. Keep every Sweep.check
using its original Boolean test, billOK, laneFact and the final
dot comparisons. This cost belongs to G6.2 **outside S**. Never
subtract it from the root-only projection.

## Scalar replay

For a fixed anchor y, compute rows e=0 through min(2048,y+D)−1.
Let l(e)=max(0,start(e)−g). Record a prefix array P_e of length
e−l(e)+1 starting with zero. At row e and l(e)≤r<e use

    X = P_r[max(0,l(e)−l(r))] + [r=0]·2^bits
    U = units(level(e),(y+2049−e) mod 2049)
    F = ceil((c₁+c₂U)X / 2^shift).

Append the previous prefix plus F. When l(e)≤l(r) the read
is zero before the seed. Otherwise the number of included
entries is exactly l(e)−l(r), at most r−l(r). Thus it reads
the total when r=l(e) and the specified proper prefix otherwise.
Induction on e now identifies X with the corresponding scalar
read in sweep_gen.run. The unit and coefficient inputs coincide.
The work guard and the coefficient guard give F<2^(work+10)
as checked at each step. The displayed formula therefore agrees
with masking the rounded fee to work+10 bits. Summing these
entries gives the asserted prefix invariant. Output the last
prefix plus the row-zero seed at every y≤e<y+D in range.
The anchor is the same regardless of how blocks are grouped.

In the numerical driver work≤78 and shift≤32. The factor is
at most 2^(shift+10), so multiplying by X<2^work and adding
the ceiling adjustment stays below 2^121. The prefix sum of
at most 2048 such rounded fees is below 2^99. Use unsigned
128-bit intermediates with assertions enabled. The final bill
dot product uses unbounded integers.

## Reproduction

    clang++ -std=c++17 -O2 docs/reduction/scripts/AreaScalar2752.cpp -o "$tmp/area"
    python3 -I -B docs/reduction/scripts/AreaOutput2752.py "$tmp/area"

The 60 ordered bill totals reproduce the published digest
`a01d83ffdc87e75b9dd611d1df63bfe229144e4482b71bec6e443196bec395b1`.
Driver stdout SHA256
`9ecc85b90b9ecac4fdfae289c4b42dfb9fc1ac954b9ff6694f850f06db91af1a`.
The original 1464 lists take 2930426 B in digits and one
separator per entry. The final bracket adjustment, declarations
and proofs are excluded. Taking only N=2049−L outputs on each
side as in the aligned schedule gives 243300 entries and
2908839 B. Reading order in the driver is increasing stop.
Reverse within each interval for the actual checked lists.

## Two alternatives

**Packed.** For each list prepend a seven-bit length to each
minimal binary magnitude. Read the first length from the low
seven bits, shift by seven, take that many bits, and repeat
for the known number of entries. Zero has length zero. Every
length is below 128 by the prefix bound. Induction on the list
proves exact recovery by quotient and remainder. The driver
groups by regular blocks truncated to N, checks all round trips,
and counts 1605672 B under printable base85 or 2570397 B using
hex. Reversing a list leaves its bit count unchanged since each
nonempty magnitude begins with a one, and each zero has seven
bits. For trailing zero codes the integer representation can
drop high zero bits. To cover this and changed group boundaries
allow 40000 B including decoding and framing. Keep each check
on the decoded list. At 25 μs per entry twice plus conversion
allow 20 s.

**Generate.** Use a shared pure scalar generator with the same
recursion. Materialize the output once per group through the
existing constant evaluation facility. No producer is trusted
and no digest is checked instead of the original sweep.
The actual certificate compares every output and checks the
guards as before. Allow 95000 B for producer, arguments and
glue. With 27385856 scalar rows and 689730340 scalar reads
before truncation, allow 500 s at 0.5 μs per read and 5 μs
per row. These counts sum 2048/D−floor(e/D) and that number
times e−l(e) over lanes, sides and e<2048. The C++ replay
is a separate numerical test, not a Lean timing.

## Census alternatives

| Source ID | Time ID | Option | Stage | Owner | Evidence | Δ μG | Δ B | Δ s |
|---|---|---|---:|---|---|---:|---:|---:|
| 10.7.6.2 | 11.5.6.2 | Packed | 3 | astra-w17 | AreaOutput2752 scalar replay | 0 | −1263167 | +20 |
| 10.7.6.2 | 11.5.6.2 | Generate | 3 | astra-w17 | AreaOutput2752 scalar replay | 0 | −2813839 | +500 |

These mutually exclusive estimates use the 2908839 B supplier
payload baseline. Medium proof risk for both, high time risk
for generation. Keeping the packed version buys 480 modeled
seconds for 1550672 B relative to generation. Reprice any
other supplier overlap before adoption.
