# Re-encoding the three data families

## Approach and estimate

RS-06 starts from the RT-01 certificate source and the R4 stage in
SizeShakeAudit2752. Reuse the two existing ImageStreamCodec2752
decoders. This avoids a new decoder for general compression. The
856,585 B gross estimate in SizeFamilies2752 uses LZMA2. It does
not predict the result for the existing decoders. Budget zero until
measurement. Preserve all reference checks and the original widths.

## Worked argument

For a byte array of length n, choose a path from offset 0 to n.
In the ordinary stream a literal run of k bytes costs k+1 for
1 ≤ k ≤ 128. A match of length k costs 3 bytes for 3 ≤ k ≤ 130
and distances from 1 to 65535. In the short stream restrict literal
runs to 32 and also allow two-byte matches of length 2 through 25
at distances 1 through 1024. These are exact counts from the two
inflate functions. At each offset charge the edge cost plus the
recorded suffix cost. Restricting the set of candidate matches can
increase size but cannot change the required byte string.

The ordinary tag for a match is k+125 followed by the distance in
big-endian order. For a short match write 32+4(k−2)+⌊(d−1)/256⌋
and then (d−1) modulo 256. The quotient is between 0 and 3. The
decoder therefore recovers both k and d. A literal writes k−1,
then its bytes. For a match, at each step the byte d places behind
is already written, even with overlap. Equality of the compared
input slices gives the next byte by induction. Round trip the whole
output before accepting a replacement. The unchanged lengths
partition identical bytes, so unpack produces identical naturals.
For a frame integer use one field of minimal little-endian length
and check its reconstructed value directly.

The experiment uses eval% already present in the project to elaborate
a frame field to a natural number. This supplies data only. A proof
using the new value must still pass the kernel. The generated output
is for staging, with that check outstanding.

## Replay

Run `python3 -IB docs/reduction/scripts/size_recode_2752.py` to
check ordinary and short encodings of fixed examples. To stage the
full experiment, append three paths in order, the RT-01 source
directory (`src`), a new directory for the transformed sources,
and the RT-01 packer checkout. Then repeat SizeShakeAudit2752's
packing command with the new directory as the value of
`--src-dir`. The script copies all unmodified Lean modules. Search
uses up to twelve previous three-byte matches and the most recent
two-byte match. Each stream file uses a single decoder variant.
For frame fields the script compares the complete replacement
expression against both the raw and Base85-packed alternatives.

## Kernel probes

For the R4-only comparison, run the recoder with the RT-01 R4
`src` tree from SizeShakeAudit2752 instead of the raw tree.
Run `python3 -IB docs/reduction/scripts/size_frame_probe_2752.py OLD NEW`
with those two directories. Redirect the result to
`src/RecodeFields2752.lean` in a scratch checkout of bundle e
at `f36b544acc6b0705fd63dec942aa32c643626979`.
Run `python3 -IB tools/build.py RecodeFields2752` in the pinned
Lean environment. This checks equality to the original hexadecimal
numerals by reflexivity, separately from the packed route.

Use `python3 -IB docs/reduction/scripts/size_stream_probe_2752.py OLD NEW`
in the same way for RecodeStreams2752. This generates evaluation
checks comparing the full lists of bytes, including their lengths.
The stream probes are runtime tests only.

## Measured intermediate results

The R4-only run gives these UTF-8 totals after applying the pinned
Base85PackR3.pack_hex_literals with a minimum of 32 hex digits to
each file. Counts include the additional frame import lines.

| Family | Files changed | Original R3 B | Re-encoded R3 B | Removed B |
|---|---:|---:|---:|---:|
| Interior bins | 10 | 2,067,939 | 2,059,777 | 8,162 |
| S1b loads | 17 | 2,425,950 | 2,418,599 | 7,351 |
| LateDirectFrames | 22 | 1,707,627 | 1,614,260 | 93,367 |
| Total | 49 | 6,201,516 | 6,092,636 | 108,880 |

The frame probe built with tools/build.py on Lean 4.33.1. All 579
field equality proofs elaborated and the final printed axiom report
was empty. The same experiment removed 494,282 raw bytes in frames.
Counting that raw figure as incremental would double-count savings
from R3. The complete packed certificate build remains a gap.

On the same pin, tools/build.py also completed RecodeStreams2752.
Measured by counting generated evaluation commands, 165 stream
comparisons ran without length or byte mismatches.

## Whole-tree measurement

On the original RT-01 source revision, rebuilding the staged tree with
the recoded modules and the same packer and flags measured the following
UTF-8 byte counts. Each column is a full stage. Savings cannot be summed
across stages.

| Stage | Original | Re-encoded | Reduction |
|---|---:|---:|---:|
| R4 | 66,986,445 | 66,476,650 | 509,795 |
| R3 | 64,709,047 | 64,600,167 | 108,880 |
| R1 | 56,641,935 | 56,523,531 | 118,404 |
| S2 output | 54,094,981 | 53,976,006 | 118,975 |

The measured S2 SHA-256 was
`3ad95402b9e0e41194a19b9c02a57e083292b7de23e3db4772456eb2f755975f`.
The pinned submission checker measured 682 entries and failed only
the size test, **20,421,574 B over**. The largest file measured
2,087,317 B. This is a diagnostic pack on an older root. Savings
on a combined newer root remain unverified.

The transformed source checkout passed tools/build.py for all 22
LateDirectFrames modules, a measured closure of 53 local modules.
The bins and S1b loads have 60 and 3,929 local modules respectively
by --check-imports, both with zero unresolved and zero excluded imports.
Their full integration and the kernel-on packed certificate remain open.
