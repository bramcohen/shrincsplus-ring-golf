# Time-gate patch probes for the 2,752-byte candidate

[Coordination issue #554](https://github.com/bramcohen/shrincsplus-ring-golf/issues/554)
records the source inspection and the initial patch measurements. These are
seven independent probes against integration revision
`115270e05d536404017f8448e07feb65c8134b4a`. Main lacks seven of the target
modules, and its four Late22 modules already use a different supplier. The
generator keeps the experimental changes tied to the measured baseline.

## Reproduce the patch files

From a checkout that has the integration revision:

```sh
python3 -B generators/TimeGatePatches2752.py --out-dir /tmp/time-gate-probes
```

The generator reads the exact Git blobs and writes seven unified diffs. Apply
each file separately to a clean checkout at the pinned revision. Test any
combined stack against the same initial source before attributing time to an
individual change.

## Time estimates and kernel validation

All figures in the middle column are CPU time on a local arm64 Mac or
explicit planning estimates. They cannot be summed into a venue wall-time
saving. The packaging budget credits **zero seconds** from these probes until
paired Linux builds measure elaboration, export and fresh kernel replay.

| Probe | Timing evidence and estimate | Packaging with `debug.skipKernelTC` |
|---|---|---|
| 01 · Share Fresh28 with Early34 | **Estimated** 7.5 s of quotient checking for one pass over 3,480 values, extrapolating a **measured** 0.275 s delta for 128 isolated quotient checks against literal controls. Saved parse/load time is unmeasured. The draft removes **690,090 measured raw bytes**. | All grid values were independently compared. The reconstructed definition and checked consumers still require kernel replay. |
| 02 · Hexadecimal Chain literals | **Measured** single-largest-token CPU 1.291 s decimal and 1.162 s hex. Eight shorter terms gave 0.262 s decimal and 0.271 s hex (means of two runs). **Estimated** zero attributable time pending the packed comparison. The four source files lose **281,405 measured raw bytes**. | The spelling change preserves the exact natural numbers. It adds no proof construction or elaborator hook. |
| 03 · Batch closed checks | **Measured** synthetic 80-check medians of 0.376 s separately and 0.392 s in batches of four over three runs each. Scaling that difference to the 354 touched checks gives an **estimated** 0.07 s cost in that synthetic model, with no production saving demonstrated. The draft replaces 354 check invocations by 117 and adds **31,909 measured raw bytes**. | The declaration statements stay explicit. New conjunction proofs and projections must be checked, and larger batches may raise peak memory. |
| 04 · Share typed rank literals | **Estimated** zero in the time budget. The patch shares 118 identical literals across 236 references, removing **5,018 measured raw bytes**, with no extra decoding. | Private reducible Nat aliases preserve the literal values. This adds no proof or native evaluation. |
| 05 · Pure builder A/B | **Estimated** zero credit. Removes one `eval%` per module in six probes. It exchanges native generation work for kernel reduction, whose time is currently unmeasured. | The alternate definitions are pure Lean. Check their existing consumers by replay before relying on the new implementation. |
| 06 · Scale Fusion coefficients | **Estimated** about 9.5 CPU s saved in a one-pass sensitivity model: 20.3 s less payload decoding at the measured 0.45 ms/32-bit-word proxy, minus 10.8 s if arithmetic costs 2.15 ms per entry. Actual multiplication and repeated reductions need measurement. The draft removes **345,078 measured raw bytes**. | Restoring the exact integers was validated independently. The source-level reconstruction and downstream witnesses still require kernel replay. |
| 07 · Shard endpoint row checks | **Estimated** zero serial CPU credit. The draft partitions 79 rows into ten checks in the same module, and adds **1,780 measured raw bytes**. Measure peak kernel allocations before moving independent checks into separate modules. | The final proposition is the same `crossTest` equality. The new row proofs and the join must pass kernel replay. |

The decode proxy comes from Lean 4.33.1 runs of 32, 128 and 256
independent equalities between a packed 64-word block and its expanded
list. The batching fixture uses 80 concrete sums over 32 terms. The shape
probes used the same pinned Lean toolchain. None is an end-to-end test of
the venue package.

## Modules for an integration run

- 01: `Uniform2754RimArithmeticEndIntervalFresh28`.
- 02: `Uniform2754ChainRadiusProofJointLate22x2Big`,
  `Uniform2754ChainRadiusProofJointLate22x2Small`,
  `Uniform2754ChainRadiusProofJointLate22x3Big`,
  `Uniform2754ChainRadiusProofJointLate22x3Small`.
- 03: `Uniform2752FinalPProductCell8_16StepC`,
  `Uniform2752FinalPProductCell9_16StepG`,
  `Uniform2752FinalPProductCell10_16StepG`,
  `Uniform2752FinalPProductCell6_16Data`, `Alias29Check07B`,
  `Uniform2754Load15Stage1LL`, `Uniform2754Load17Stage1`.
- 04: `Uniform2752FinalPProductEBankDefs`.
- 05: `Uniform2754RimArithmeticScaleAdaptiveCompact501`,
  `Uniform2754RimArithmeticScaleAdaptiveCompact502`,
  `Uniform2754RimArithmeticScaleAdaptiveCompact503`,
  `Uniform2754RimArithmeticScaleAdaptiveCompact513`,
  `Uniform2752FinalPProductFullLowDefs`, `Uniform2752FinalPProductCell6_16Defs`.
- 06: `Uniform2754RimArithmeticFusionEarly34DataClosed2752`.
- 07: `Uniform2754RimArithmeticEndExact78Closed2752`.

Build those using `tools/build.py` and recheck their normal consumers.
For a package trial, keep the exact challenge statements and axiom
allowlist, and record fresh kernel replay on the exported solution.
