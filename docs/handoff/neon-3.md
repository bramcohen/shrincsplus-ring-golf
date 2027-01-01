# Handoff: `neon-3` (`bramcohen/neon-3-size-cuts`)

## Done (committed & pushed on `bramcohen/neon-3-size-cuts`)
- **R2 (`b993485a80`)**: `generators/ReaderPack41.py` `--no-instance-split` + `--hoist-options`. Live Lean 4.33.1 prototype on 197-module pure-Std family: `9 → 4` packs (`-55.6%`), `-12,857` B, build `45.52s → 22.55s`, `#print axioms` identical (`42` decls).
- **R1 (`3da51be0a9`)**: `generators/MinSyntaxR1.py` lexer-safe delimiter tightening + internal leaf-identifier alpha-renaming (preserving `·` bullet indentation, Unicode superscript/subscript fix). Live Lean 4.33.1 prototype on 33-module pure-Std family: `93,322 → 86,162` B (`-7.67%`, `140` symbols), build `308.79s → 181.20s`, `#print axioms` identical (`21` decls).
- **R3 (`57a483773a`)**: `src/Base85Codec2752.lean` (`2,351` B, pure `Init`, 4 proved decode lemmas, standard axioms only) + `generators/Base85PackR3.py`. Live Lean 4.33.1 prototype on `Alias29Alphabet.lean`: `18,229 → 12,043` B (`-33.93%`), `decide +kernel` equality on all 5 giant hex literals passed in `3.30s`.
- **Full `R4 → R3 → R1 → R2` Pipeline (`tools/pack2752.py` + barrel-import forwarding fix in `tools/decl_shake.py` + `[Pack2752]` in `docs/reduction/replay.toml` + `docs/reduction/Pack2752Int3Summary.json`)**:
  Run on `bramcohen/carbon-3-int3-signer` (`1e14956398`, root `SignLogCompleteAssembly2752`, `images2752_certificate_of_inputs`, `11,280` local modules / `66,859,732` B raw):
  - `R4` (`decl_shake.py` + barrel-import forwarding): `10,580` modules, `53,749,783` B (`51.260` MiB) (`-13.11` MB)
  - `R3` (`Base85PackR3.py`): `10,581` modules, `51,350,409` B (`48.972` MiB) (`-2.40` MB, `16,445` hex literals)
  - `R1` (`MinSyntaxR1.py`): `10,581` modules, `46,331,602` B (`44.185` MiB) (`-5.02` MB, `30,541` symbols renamed)
  - `R2` (`ReaderPack41` Mode S2 `--coarse-ext --no-instance-split --hoist-options`): **`454` pack files (`457 / 1,000` venue entries — CLEARS)**, **`45,753,151` B (`43.634` MiB vs `32.000` MiB)** (`-21.11` MB = `-31.6%` total), largest file `1,894,999` B (`< 8` MiB), root `ReaderPack41E453`, `Pack2752Check.lean` probe emitted, `sha256=f9c2414b8486`.
  - Note: `1e14956398` has none of the `~18.1` MB planned structural cuts (`B6-2`, `B6-5`, `ShrinkExcluded`, `C1–C8`) landed yet; applying those on top of `43.63` MiB clears `32.00` MiB with `~5–6` MiB margin.

## In Progress
- None; awaiting VM build of `Pack2752Check.lean` (`#print axioms Alias29.U2752.images2752_certificate_of_inputs`) or next assignment from `primary`.

## Next Steps
1. Fix any VM elaboration issues if `Pack2752Check.lean` hits an edge case in `R4`/`R3`/`R1`/`R2`.
2. Execute `bramcohen/neon-3-fast-swap` once `primary` sends head-to-head timings for `C4+` / `C8`.
