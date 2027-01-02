# Three large generated families in the reduced certificate

RS-02 is an encoding experiment. Its results are estimates of possible
savings. No reduction is credited to the submission until the replacement
has been checked in Lean, packed and measured on the certificate route.

## Selection and attribution

For the source revision `e14a14b9617168f9055f850be9b8a6d0be7b5c2f`,
group reachable file stems by replacing each maximal decimal run with
a placeholder. Keep the other stem characters unchanged. Sum UTF-8 file
sizes at the last stage before modules are merged (R1). The three
largest groups under this rule are below. Counts are measured on the
RT-01 pack with `tools/pack2752.py` at
`17953096b66545ace60eec520c5f2be8699db627`.

| Family | Files | R1 bytes | Final namespace bytes |
|---|---:|---:|---:|
| Uniform2752S1bLoad…Data | 17 | 2,381,398 | 2,456,269 |
| Uniform2752InteriorBandSieveBinsData… | 34 | 2,055,391 | 2,051,093 |
| LateDirectFrames… | 22 | 1,703,579 | 1,702,479 |

The fourth group under the same rule is LateWeightedShare with
1,131,989 R1 bytes. Combining different suffixes or counting all
modules in an entire mathematical route changes the grouping.
The final column counts the complete packed namespace blocks containing
the data. It excludes shared file headers. In particular the S1b
namespaces also contain adjacent proof sections, so their total is
larger than the R1 figure. The comparison below charges savings against
literal payloads only.

## Alternatives

* **S1b.** Keep the width-specific lists and their checks. Decode the
  existing split, front, price and miscellaneous streams to bytes before
  combining them in source order within each load. This lets the three
  widths share a compression dictionary without importing other loads.
* **Interior bins.** Combine the mask and value fragments within each bin,
  keeping their separate lengths. The two empty bins retain their current
  definitions. Keep the checks of every unpacked row against the
  reference functions.
* **LateDirectFrames.** Recover the natural numbers before Base85
  conversion. Store their minimal little-endian bytes in one stream per
  frame module, restoring each natural number at its call site. This
  retains byte-aligned patterns that conversion to large base-85 integers
  obscures. Sharing identical encoded integers alone offers little here.
  The measured 2,096 occurrences contain 1,946 distinct strings and
  dropping all duplicate payloads would remove only 13,617 bytes before
  charging any references.

## Reproduction

Run `python3 -IB docs/reduction/scripts/size_families_2752.py` in a
checkout with the pinned certificate revision fetched. Pass
`--venue PATH` for an additional comparison with the unpacked S2
submission directory from RT-01. The script reads the sources with Git.
For each replacement, it prefixes every field with its byte count in
four little-endian bytes, uses one raw LZMA2 stream per nonempty module
and re-encodes the result with the string-safe Base85 alphabet. It
checks the inverse operation on each framed byte sequence. With
`--venue` it also compares occurrence counts and payload lengths
against the actual emitted text.

LZMA2 here is a size probe. A candidate needs a permitted decoder,
bound checks on lengths and indices, and kernel-checked consumer proofs.
No external decompressor is assumed in the venue. A decoder would
also add elaboration time and memory. The run below measures neither.

## Payload measurement and forecast

The first two byte columns are measured by the replay. The last column
estimates the gross source saving if a Lean implementation can reproduce
the same payload lengths. It holds nonliteral source constant.

| Family | Current payload | Trial payload | Estimated gross saving |
|---|---:|---:|---:|
| S1b | 2,115,433 | 1,614,698 | 500,735 |
| Interior bins | 2,011,976 | 1,871,269 | 140,707 |
| LateDirectFrames | 1,576,859 | 1,361,716 | 215,143 |
| Total | 5,704,268 | 4,847,683 | 856,585 |

With a shared decoder of D packed bytes and net integration cost I,
the estimate is 856,585 − D − I bytes. D and I are unmeasured.
The size ledger should credit zero until integration. Even eliminating
all three current payloads without any replacement would leave
14,836,281 bytes of the measured RT-01 overage. In particular, savings
from removing an entire route must not be added to compression savings
on the same data.
