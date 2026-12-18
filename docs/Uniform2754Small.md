# Scalar fallback verification

[SmallCertified](../src/Uniform2754SmallCertified.lean) proves the scalar fallback for each population from 1 through 28 and each supported width. The final theorems are Series.fallback and Series.fallbackRadius. The former supplies the scalar receipt and the latter supplies the local price when a detailed transition goes to the fallback. Both passed with propext, Classical.choice and Quot.sound. There is no remaining numerical premise on these fallback tables.

[SmallAll](../src/Uniform2754SmallAll.lean) performs the backward arithmetic. [ChainBinsShape](../src/Uniform2754ChainBinsShape.lean) reduces its LowMass hypothesis to six histograms. [SmallGrid](../src/Uniform2754SmallGrid.lean) identifies their packed coefficients using signed threshold sums. The six Plane checks cover 35,410 thresholds. [SmallCertified](../src/Uniform2754SmallCertified.lean) combines the two proofs. The overall comparison still needs the detailed continuation tables, the final aggregation and the remaining costs.

## Arithmetic

1. The 28 generated population modules each verify 21 blocks. Widths 16, 32 and 64 use separate entries through block 4, then share blocks 5 through 10. Block 11 uses checked terminal values. No estimate enters this step.
2. Below or at eight active companions the mass table is an input. Above eight, powers of two linear polynomials count survivors with the rank check waived. A base of 2^192 prevents carries, proved in [SmallWide](../src/Uniform2754SmallWide.lean).
3. The scalar row uses d = 111/100. A survivor count i leaves a factor d^(2(k+m−i)). The dot product rounds upward on a grid of 2^−244. [SmallDot](../src/Uniform2754SmallDot.lean) proves the bound for each m.
4. Multiply packed prices by powers of the two selection factors and read the top coefficient. [SmallPacked](../src/Uniform2754SmallPacked.lean) proves the 600-bit fields remain carry-free under the checked size test. [SmallTest](../src/Uniform2754SmallTest.lean) compares every possible H+W count to the table price with factor d^(H+W).
5. [SmallWire](../src/Uniform2754SmallWire.lean) identifies the prefix rates and connects the integer tests to both high-load convolution and terminal values. [SmallFinish](../src/Uniform2754SmallFinish.lean) assembles the receipt.

## Reproduction

Run from this directory using the GMP and Python dependencies of uniform2754_chain.sh. Generate the threshold profiles and raw rows with the same commands as that script, preserving both files. Then run the following commands using those paths.

```sh
python3 -B uniform2754_small_exact.py /tmp/chain3.rows
python3 -B uniform2754_small_series.py /tmp/chain3.rows 0 $(seq 1 28)
python3 -B uniform2754_small_all.py
python3 -B uniform2754_small_profiles.py /tmp/leanchain.profiles /tmp/chain3.rows
python3 -B uniform2754_small_planes.py /tmp/leanchain.profiles
python3 -B uniform2754_small_replay.py
```

The generated sources are checked in. Building the proofs does not require regenerating them. [Population measurements](Uniform2754SmallQMetrics.jsonl) total 321.0 wall seconds and 279.7 CPU seconds with peak 4.76 GiB over the individual population runs. [Combined import and helpers](Uniform2754SmallMetrics.jsonl) include a separate 14.9 second final import at 6.40 GiB. These numbers exclude other prerequisites and detailed tables. No ledger credit is taken.
