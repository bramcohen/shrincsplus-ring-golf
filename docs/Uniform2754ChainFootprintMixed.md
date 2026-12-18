# Mixed proof size and numerical coverage

The projected limit is 33,554,432 source bytes. [The model](Uniform2754ChainFootprintMixed.py) uses grouped imports and a partial list of roots. Run it in the trade2755 directory. Add --audit to regenerate the independent equality tests. The measured models use 533 bundles.

| Model | Bytes | Remaining bytes |
|---|---:|---:|
| Grouped | 35,455,609 | −1,901,177 |
| Shortened namespace references | 34,204,355 | −649,923 |
| Aggressive shortening of declared names too | 32,747,344 | +807,088 |

Only the last estimate fits. It assumes successful renaming. More modules are still needed for arithmetic, comparison and executable refinement. No final artifact has been measured or submitted.

## Checks

* [Compact geometry](Uniform2754ChainLateProofSmallGraph.lean) builds proposals in reverse endpoint order. Lean checked all heights 2 through 11 and the [combined interface](Uniform2754ChainLateProofSmallProfiles.lean) with the original target values. This replaces the original Profiles source in the packing model. Select one provider of those declarations when assembling.
* [Repeated families](Uniform2754ChainFootprintFamilies.py) cover 70 stage and 171 band sources. The pilot modules test load 15 stage 9 and the first block-4 band. Remaining generated modules need replay in their final layout.
* [Compact numbers](Uniform2754ChainFootprintCompactNat.py) writes literals using byte runs and backward references. All 4,916 distinct literals were verified by rfl in Lean, 749,584,384 bytes peak RSS. The generated audit file belongs outside the submission. The decoder produces a natural number expression. Proofs using each value still need their normal checks.
* [Row pricing](../src/Uniform2754ChainPrefixProofSettlement.lean) uses the [integer recurrence](../src/Uniform2754ChainPrefixProofBeginning.lean). [Exact coefficient extraction](../src/Uniform2754ChainPrefixProofFetch.lean) is shared across all centered counts within the same cut. The four numerical pilots use width 16, block index 9, two early and two late arrivals, both flags false, tag 2. Their maximum active counts are 6, 14, 22 and 28. The last [pilot](Uniform2754ChainPrefixProofPilotK24.lean) passed at 12,504,547,328 bytes RSS. Schedule it separately from other large jobs. This tests one part of the full transition table.

The [current metrics](Uniform2754ChainProofMetrics.csv) describe successful checks by source digest. A file can require replay after its imports change. The timing rows include development alternatives and overlap. Their sum is unsuitable as a final runtime estimate.

## Updated projection with more of the implementation

[FootprintSix](Uniform2754ChainFootprintSix.py) includes the new assembly and warm price roots. As of 16 December, the expanded partial closure projects to 38,999,446 bytes after the 2,000-name estimate. This supersedes the smaller forecast above. Additional generated checks, endpoints, the final assembly and a clean grouped replay remain open.

A compact alternative replaces the literal degree tables with checked calculations. Generate it with Uniform2754ChainOrderedProofNativeCompact.py in an empty staging directory. Run [FootprintCuts](Uniform2754ChainFootprintCuts.py) with --overlay= followed immediately by that directory path. The projection for the smaller representation was 36,897,049 bytes, then 35,188,502 with whitespace and diagnostic reductions, then 34,401,276 with more name shortening. This is still 846,844 bytes above the cap. These measurements model source size only. The whitespace and naming estimates have no Lean replay. Differences in raw module sizes overlap with earlier literal compression and must not be counted twice.

The 16 December run including MachineEnd, JointShiftInvoice, PooledPrice and OpenEnd estimates 37,113,015 bytes with the compact overlay, 35,394,230 with additional whitespace cuts and 34,600,218 with extended name shortening. The last figure is 1,045,786 above the 33,554,432 byte cap. This remains a partial tree. None of the name or whitespace edits has been replayed as a submission. The compact overlay is under individual verification.
