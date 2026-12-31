# Extend the two paired Product batches at their high end

W21.83 keeps the 142-bit representation of ReaderStride2752
and the split packing of PC. It changes only the cell batches.
Use W21.63 and W21.82 for the price. Keep the guard, offer,
schedule, projection, root and metadata arguments. The two
width-16 lists in low-to-high digit order are

    12,13,14,15,16,17,18,9,10,11
    19,20,21,22,23,24,25,26,27.

Immediately after each list process the seven width-32 cells
at its first seven loads. This absorbs the earlier five-cell
batch. Sorting the enlarged lists by load would require a new
projection at the first width-32 batch.

## Transport

For the dense result use L=284, for the shifted convolution
use L=64·142. The low seven slots can be recovered with
the following general statement.

~~~lean
theorem batch_low (z L n i a b : ℕ) (hi : i < n)
    (hw : a + b ≤ L) :
    (z % 2^(L*n)) / 2^(L*i+a) % 2^b =
      z / 2^(L*i+a) % 2^b
~~~

By hi, L·i+a+b ≤ L·(i+1) ≤ L·n. Write z as its
remainder plus 2^(L·n) times its quotient. After division
by 2^(L·i+a), the second summand contributes a multiple of
2^b by pow_add, proving the claim. The argument includes
zero-length fields.

For any cell t, after the common shift by 13 digits, the
51 panel outputs have source indices between 64t and 64t+63
by the shift bound 13. Thus they depend only on that cell.
The bound 2^133 on intermediate coefficients still applies
to the discarded positions as each fixed edge weight reads
at most one input digit at a given exponent. In particular
there is no carry from the discarded cells into the retained
ones. Keep the low seven slots **after** the common shift.
Only the low 51 panel positions of each slot are meaningful.
The remaining positions next to the eighth cell need not
match a fresh seven-cell convolution. Use batch_low with
a=0 and b=51·142. Both dense digits are read by the same
lemma using b=284.

For the stage-four cache keep the key and the exact order of
the first seven q values. ReaderWidth2752 supplies identical
guard and stage 10 through 5 outputs there, hence the same
inputs to these projections. Check that every reused contract
key occurs in the preceding width-16 batch. The other stages
use ordinary cell-local extraction. Stage-three shift merging
can independently be turned off. For W21.82 the representative
proof still applies in every component, including the appended
cells. No hypotheses on shared continuation at loads 9–11,
26 or 27 are needed.

## Size of individual words

For n cells the convolution bound is 142(64n+13) bits.
At n=10 this gives 92726 bits, above the former 65462.
Large shifts can be split into three shifts of at most 32768
using multiplication by powers of two or successive Euclidean
division. Construct masks by the same shifts and subtraction.
This bounds individual shift amounts only. The verifier must
accept the larger naturals and the resident memory of the
whole batch. Keep the original PB variant as fallback until
a full ten-cell queue pilot and replay both succeed.

## Reproduction and incremental price

From the repo root with the gcontract.py and report inputs
of ReaderGuardContract2752 at cd573c2b1 run

~~~sh
python3 -I -B docs/reduction/scripts/ReaderTen2752.py run < "$scratch/gcontract.py" > "$scratch/ten.py"
python3 -I -B "$scratch/ten.py" "$rows"
python3 -I -B docs/reduction/scripts/ReaderTen2752.py cuts < docs/reduction/scripts/ReaderIntervalCuts2752.py > "$scratch/tencuts.py"
python3 -I -B "$scratch/tencuts.py"
~~~

SHA-256 of ten.py, its report with LF, tencuts.py and the
count records respectively

~~~
c28c760db532ff1c2ccd5a2f8f6a0ffa62e187aa18b97ce5761f3faa8e003355
50c9f8110082553bf8287aae69dba92adeec408c8ea4a9641e9513457ff6a32a
78e51462ef2664113784b3e5f739ed9f1603e40fc8fa4bd7d6af19883bebdf2c
edaf01eb66fa74f7c4b0eb08393b93617bd9e9cc45b179d8dfe62707a6a0354f
~~~

All 33 rows and targets agree. The 84-row totals remain
28079.496725589, 9623.986783155 and 7034.283003746 μG.
Maximum observed convolution length 92690 bits. The same
3342 stage-four hits are retained. Contractions drop from
59915 to 42870. Edge visits drop from 736032 to 528508,
while the sum of batch lengths over those visits stays at
4737176. The old five-cell batch had 207524 visits and all
others used seven cells.

Apply only the fixed half of the PC visit cost as in W21.82,
giving 5372.37 · 207524 / (2 · 822160) = 678.028432 CPU s.
Hold the variable cost fixed since the number of cell slots
is unchanged. Reserve 178.028432 s for wider operations,
the change of order and projection. Net sensitivity −500
CPU seconds with no credit for fewer launches. If memory
or nonlinear costs exceed this allowance, reprice the plan.
At fixed slice caps the contract stream now has 692 slices
and all streams total 6488 slices in 1907 quartets. Save
72·112 B and allow 20064 B for wiring and transport.
Net +12000 B over the W21.82 baseline, zero μG.
