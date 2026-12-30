# Final closure audit at 2,752 bytes

Source checkout `1df039167`. Paper estimates only. Times below are
historical measurements or explicitly stated planning assumptions.
Source changes count UTF-8 text before helpers, imports and proof edits.
Keep all final numerical inequalities and the original domain of each check.

## Lossless high profiles

[ReaderCostAudit](ReaderCostAudit2752.md) §2 replaces the low and broad
tables by the two functions in Compact.Verified but leaves high alone.
The high output is checked for domination, so substituting an arbitrary
exact row would be unjustified. The following smaller witness preserves
every old high bit. It does not require generating a new envelope.

| Uniform2754PairedLowProfile | Rows | Pairs | Nonzero pairs | High bytes | Replacement | High saved | Low and wide saved |
|---|---:|---:|---:|---:|---:|---:|---:|
| 17B7 | 90 | 3930 | 2485 | 1194276 | 59523 | 1134753 | 6062901 |
| 17B9 | 90 | 3930 | 2485 | 1194626 | 59683 | 1134943 | 6064104 |
| 28B7 | 132 | 9504 | 6138 | 3684447 | 232548 | 3451899 | 15485940 |
| 28B9 | 132 | 9504 | 6138 | 3693420 | 232939 | 3460481 | 15505596 |

For k,d write s=365+20(k+d), n=6(k+d+1), X=2^s. Read the second
component P as n little-endian base-X fields. In all 444 explicit rows
the adjacent fields agree and their sum equals the first component A.
The duplication is suggested by the (1+X) in fullEntry multiplying
terms at even powers. We check it on the envelope itself. Retain the
17/28 dispatcher and zero defaults unchanged.

Let v_i be field 2i, g the gcd of all v_i or 1 for an all-zero row.
Write one mask bit per nonzero v_i. Pack just the positive v_i/g in
order at bit width w=max(1, bit length of the largest quotient).
The decoder scans i from zero through n/2−1. At a clear bit return zero
for that position without consuming a digit. Otherwise take the low w
bits, multiply by g, and shift the word right w. After i positions the
remaining word is the original shifted by w times the number of set
bits strictly below i, by induction. Each quotient fits one field.
Thus decoding produces v_i. Return

    (2 ∑ v_i, (1+X) ∑ v_i X^(2i)).

The second sum has no overlap after doubling the fields because v_i<X.
Both components are the old pair. This argument is for reproducing
the data. Soundness still comes from coversMatrix on every demanded
row and matrixProof, so the decoder needs no trusted input. Reuse one
decoded row for the cap and slab. Test downstream highPay as well as
the H and OK producers before claiming a timing gain.

Run `python3 -I -B docs/reduction/scripts/Shrink2752.py "$EXCLUDED"`
on the private source directory. The [counter](scripts/Shrink2752.py)
decodes the catHex trees, reconstructs each whole integer and checks
the cap. Stdout SHA-256
`0728cdbb6cfbede446ca837772a54e48f21f5893fd73cb4779b415d75e651bcb`.
The extra reduction is 9,182,076 bytes, bringing the combined profile
estimate to 52,300,617 bytes. A symbolic high envelope is another
option under [T1](../Uniform2754GatePlan.md), with a new comparison
needed if the envelope changes. Do not count the two alternatives twice.
