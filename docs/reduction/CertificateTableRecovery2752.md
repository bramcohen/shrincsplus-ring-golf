# Certificate probe table recovery

RT-02 remains open for generator provenance. The table below identifies
where a candidate output would be checked. A consumer that assumes a
premise leaves a gap until the premise has a proof.

## Measurement scope

At `g6m42/cert-asm` revision `e14a14b9617168f9055f850be9b8a6d0be7b5c2f`,
the missing-table report from `tools/build.py` for
`Uniform2752CertificateReduced` lists ten excluded imports. The counts
below are direct importing modules measured by that report. They sum to
32 import edges. The rows use the prefixes
`Uniform2754ChainRadiusProofJointShiftLight` (first six) and
`Uniform2754ChainWarmProof` (last four). Check names come from source
inspection. No kernel replay is claimed here.

| Missing suffix | Importers | Candidate source or input | Check to replay or obligation to discharge |
|---|---:|---|---|
| DueMenus | 10 | Historical Lean source A | DueOne and DuePair cases, DueJoin.allFrontDue and allRearDue, DueHigh.frontDueLe |
| FiveFlat | 7 | Historical Lean source B | FiveFlatLive2 through FiveFlatLive5 and the FiveFlatPend cases for flatLive5 and flatPend5 |
| FiveMenus | 1 | Historical Lean source C | FiveWords.frontPacked5 and rearPacked5 require allF5 and packedG5 evidence |
| Quote16 | 1 | Quote16S1 has f0, f1 and proof1 only | Complete the CountChecked steps and check PerWidth16.day0 through day7 and priced |
| Quote32 | 1 | No complete fee source identified | Check the width-specific fee transitions and PerWidth32.day0 through day7 and priced |
| Quote64 | 1 | No complete fee source identified | Check the width-specific fee transitions and PerWidth64.day0 through day7 and priced |
| Four | 5 | No mask menu source identified | FourEvens, FourOdds, FourOddsB and FourG4At2 check Front and Rear cases. MenuTrial.covered requires test evidence |
| FourCore | 2 | No complete core identified | FourEndpoints.checkThin, initialCheck and billQ4, then FourPrice assembly |
| FourRates | 2 | No complete rate source identified | FourVerify0.rate0L0 through rate0L4 and FourRootRates rate families, then FourPrice |
| TraceRootRates | 2 | TraceLight supplies candidate digits only | TraceRootStage.laneRead and TraceUsable.usable. The latter requires Correct D |

## Recovered source identities

Measured with `git ls-tree -l` at
[the due-menus revision](https://github.com/bramcohen/shrincsplus-ring-golf/tree/7a03564af29e6cb62d7cad2626e4cb7b18e06fc7/src).
Each path is `src/` plus the expanded module name and `.lean`.

| Source | Bytes | Git blob |
|---|---:|---|
| A | 4320 | `18b386565ed0f7a0871ccf2e8e846deefc47ca49` |
| B | 19840 | `36667b1200895ac680044b4ba17cfcc075c9c38d` |
| C | 6133 | `9e4171f379bc47978a7fbfb2e086634c9a6b9662` |

The lengths match the probe inventory. Size alone cannot establish
identity with the excluded files. The historical imports include
`Uniform2754ChainWarmProofFourPrice`, which still depends on missing
inputs. Recovering these three files alone cannot close the probe.

## Generator search and remaining gaps

Searching the probe's generators by module name and distinctive output
identifiers found no verified emitter for any row. The nearby WarmProofRank
and WarmProofTraceTile scripts produce catalogue and book material.
They do not establish the origin of the missing rates.

For TraceRootRates, [WalkDigits2752](https://github.com/bramcohen/shrincsplus-ring-golf/blob/81e76727bda457521e4f7bb5fe4ad8073272a52c/docs/reduction/WalkDigits2752.md)
records a comparison with recovered copies. I measured the same 58 hex
words in TraceLight lines 5–65 at the probe pin. In source order, write
each as lowercase hex without a prefix or redundant leading zeros and
append LF after each word. SHA-256 of that stream is
`9ca89761777ca870d4092355509a2c9adb9e126a27be8f507ca9560da2d69d94`.
This identifies the input stream only. The full source, default case,
wrappers and proof dependencies still need verification.

For each row the remaining provenance evidence is the original generator
and invocation, or confirmation that the module was authored directly.
Compare regenerated output against an authenticated full file, then
rebuild the consumers and the certificate root with kernel checking on.
