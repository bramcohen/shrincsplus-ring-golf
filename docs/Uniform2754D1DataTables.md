# D1 data tables kept out of the repository

**Target.** These tables serve the few-time-signature price lines, which the 2,753 line and the 2,752 candidate both keep, and the source-size gate (checklist item 4.1); no checklist item names them, and the Documents table of [CHECKLIST.md](CHECKLIST.md) gives their owner as [tables/README.md](../tables/README.md). Terms: [docs/GLOSSARY.md](GLOSSARY.md).

These CSV and text tables belong to the D1 carrier line and the gate plan. They are inputs or reports of Python generators and are not committed here; where they are kept is not stated in the public documents. Each row gives the size in bytes, the number of lines, the generator, and the SHA-256 of the file content (LF line endings).

| Table | Bytes | Lines | Generator | Content | SHA-256 |
|---|---:|---:|---|---|---|
| `Uniform2754CarrierStopCells.csv` | 8,651,489 | 30,187 | `Uniform2754CarrierStopCells.py` | Carrier stop cells: one row per (class, width, start, load) cell with its census cut and booked price; input of the stop, slack and guard tables | `b97179a7a238f063c126074e3777a8f2e5ef616e740f7df422a8afc25f4399a3` |
| `Uniform2754CarrierGuardStarts2832.csv` | 102,083 | 130 | `Uniform2754CarrierGuardStarts2832.py` | Guard starts for review dates 28 to 32 | `d30954557ba89b1550466137761e60cf636c9040dbdfa6c9f0c3ea76d4df4f78` |
| `Uniform2754HighLoadArchiveCheck.csv` | 3,400,710 | 3,161 | `Uniform2754HighLoadArchiveCheck.py` | Comparison of the archived high-load prices with the recomputed ones | `947ae6b6df5d49b51a6a241415482518129fd4f1056bace0e2735995ee5d6de5` |
| `Uniform2754HighLoadEarlyProjectedCheck.csv` | 115,190 | 792 | `Uniform2754HighLoadEarlyProjectedCheck.py` | Early projected rows against their ceilings | `73fee978a21b988cab61a5f5f58ad34e6ad79dda0ca568ad1d3a2d7b8346ab76` |
| `Uniform2754HighLoadEarlyProjectedCheckProfile.csv` | 140,958 | 792 | `Uniform2754HighLoadEarlyProjectedCheck.py` | Per-row profile of the same check | `8f2c02419f40519b5b8d10ddc3ef041dda81ae44fd46642f2988db2043c593ac` |
| `Uniform2754HighLoadEarlyProjectedCheckMisfits.csv` | 809 | 35 | `Uniform2754HighLoadEarlyProjectedCheck.py` | The rows of the early check that miss their ceiling (read by `Uniform2754HighLoadEarlyMisfits.py`) | `7e3ac4e6f0f3ec28fe72e3dc9b0a8531bf90266eee294e4afbd08650f4040300` |
| `Uniform2754HighLoadOldGap.csv` | 3,116 | 33 | `Uniform2754HighLoadOldGap.py` | Old-column gap per load | `35a2924b90c83031374c97013bc2eb44a49bbe646890c50daa26c60351de9556` |
| `Uniform2754HighLoadPolicyDefault.csv` | 6,713 | 130 | `Uniform2754HighLoadPolicyDefault.py` | Default high-load policy per cell | `256ab53561df1651bcad2d29067a0b30a3f1c9d7045f57427f7e637bd8ccf830` |
| `Uniform2754GapSheetD1.csv` | 8,699 | 13 | `Uniform2754GapSheetD1.py` | D1 gap sheet, one row per component | `e45a795d9df2227da0ee9641924225f200b7d669ead30be3159143fb49caccc7` |
| `Uniform2754GateInventory.csv` | 8,915 | 64 | `Uniform2754GateInventory.py` | Source size, file count, CPU and peak memory per component | `e0b202f17cec50bc27d7ea3bca89d127c8c65bdaae1c1e2b924e3655190ae8ab` |
| `Uniform2754GatePlan.csv` | 9,106 | 19 | hand-maintained with the gate plan | One row per table family: generator, arithmetic kind, saving | `c4fb0ac6722096506bc109ee20365620cc157af06d422d1ccd09dcddc72fd4bd` |
| `Uniform2754RuntimeEstimate.csv` | 2,589,580 | 11,843 | `Uniform2754RuntimeEstimate.py` | Recorded build time and peak per module | `dc6b40b1a9878ef6b19fbd6cca67871891c4b50b4dfe6f03e0686d732d5eddf5` |
| `Uniform2754RuntimeEstimate.txt` | 17,092 | 209 | `Uniform2754RuntimeEstimate.py` | Summary of the runtime estimate | `672491fc1a6a991b76798f384e8f7bb88f3b659b1948370e0fb20052e2eca972` |
| `Uniform2754SourceSize.csv` | 2,856,369 | 11,843 | `Uniform2754SourceSize.py` | Source bytes per module | `5d320a0d8726b7d8b1790042d88b782e3eb4c686b5cba2f3297c20763c3cf1b6` |

Total: 17,910,829 bytes in 14 files.

The Lean table modules built from `Uniform2754CarrierStopCells.csv` (`CarrierStopTable`, `CarrierSlackTable`, `CarrierGuardCells`, `CarrierGuardContact`) are on the excluded-table list (`tables/EXCLUDED.csv`) and are to be replaced by Lean-generated definitions.
