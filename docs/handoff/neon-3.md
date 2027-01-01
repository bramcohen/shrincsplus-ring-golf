# neon-3 handoff

## Current branch
- `bramcohen/neon-3-c6-pairedhigh` (branched from `98183fe479`, `bramcohen/neon-3-c1-product`).

## Done (C6 pushed)
1. **C6 (`PairedHighFast2752` from `853fbb9636` + proto `ca2f395755`)**:
   - Confirmed `PairedHigh` is 100% in `98183fe479` closure (`368` modules / `577` KB).
   - Added `Uniform2754PairedHighSlabKernelProto.lean` and `Uniform2754PairedHighSlabSoundProto.lean` from `ca2f395755`.
   - Rewrote all **61** `PairedHigh` wide/medium stage and tile `*Wide` modules (`14` wide `q=73` `Step2..9`/`StepU16..64`/`S10K9..45`, `12` medium `q=50` `MediumStep2..10`/`MediumStepU16..64`, `35` `Q{30,34,44}B*Wide`; **`548` `runHit` theorems**) to use `runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit ... = true)` — eliminating all 1.62-megabit `slab * forward` convolutions and fixing `PairedHighStep9`'s 37.98 GiB Linux OOM.
2. Static checks:
   - `SignLogCompleteAssembly2752` closure: `10,924` local modules, `0` missing imports, `DAG_ok=True`.
   - `python3 tools/build.py --source-size SignLogCompleteAssembly2752`: `51,966,656` B (`+89,603` B for the 2 shared soundness/kernel modules; C6 is a VM-time + 37.98 GiB OOM cut).
   - `python3 tools/buildable.py --check-globs`: OK (`26,769` entries).

## Next step
- Report `bramcohen/neon-3-c6-pairedhigh` SHA + probes to `primary` (copying `Census:` to `neon-2`).
- Proceed immediately to **B6-5d** (`carbon-3-base-tables` `d4faa00115`, `-4.88 MB` raw byte cut!) on `bramcohen/neon-3-b6-5d-rim` branched from this commit, then `C2` and `C3`.

## Open questions
- None.
