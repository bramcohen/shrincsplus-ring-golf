# Product Cell Tables Manifest Notes (`Band.fields`, 40 Cells)

Status: generated data and kernel-checked `Product.Receipt` / `Reentry.CellTableCV2` certificates
for the 40 Product cells (`u = 16, q = 6..27` and `u = 32, q = 9..26`), keeping each Lean module
under ~11 GB peak memory across all `q = 6..27`.

## Module Architecture

1. **Cell `(6, 16)` (standalone pilot, on `main`):**
   - `generators/CandidateProductCell6_16.py`, `tools/test_candidate_product_cell6_16.py`,
     `data/CandidateProductCell6_16.sha256`, and the 12 modules
     `src/Uniform2752FinalPProductCell6_16{Defs,GBankA,GBankB,EBankA1..A4,EBankB1..B4,Data}.lean`.

2. **Remaining 39 Product cells (`generators/CandidateProductCells.py`):**
   - Run `python3 -B -m unittest tools.test_candidate_product_cells` for all receipt,
     radius and manifest checks. The manifest test runs the unpacked checks on the
     latest batch’s first two cells and the radius checks on its first and last cells
     before releasing each store. The separate radius test covers `(7, 16)` and
     `(8, 16)`. Fast emission still uses independently computed inputs.
   - **Shared foundation (`20` Lean modules, built once for all 39 cells):**
     - `src/Uniform2752FinalPProductCellCommon.lean`: shared bank types (including sparse
       `PairBank.empty`), `eval%`-materialized `Mix.State` rank banks for `capN = min(q, 9) ∈ {6, 7, 8, 9}`,
       general-`q` guard evaluator, hex-packed `CompactEdge` unpacker, general-`(q, u)` `rawOffers`,
       contract-memoized `cBank` bridge `checkStepFast_to_checkStep`, polymorphic
       `receiptOfCellChecks`, concrete root-fiber carriers `(CCell, νCell, ZCell, hZCell)`,
       named status-(c) open hypothesis `ScalarRootBound`, and `CellTableC` builders.
     - `src/Uniform2752FinalPProductCellCommonV2.lean`: unrounded rational offer mirror
       `rawOffersExact` / `exactOffersOf` (`Oe.wt = 2^20 * weight * share * part`), unconditional
       ceiling bridge `rat_ceil_div_eq_ceilDiv_all`, zero-`decide` rounding identity
       `roundOffers_exactOffersOf_eq : roundOffers (exactOffersOf ...) = offersOf ...`, zero-`decide`
       admissibility `offersOK_of_receipt`, and `Reentry.CellTableCV2 k i` constructors
       `cellTableV2{Le8,Ge9}{Of,From}Receipt` (pinning `O := roundOffers Oe` and
       `Cst := CstPhysV2 k q Oe` via `CellTableCV2.toC`).
     - `src/Uniform2752FinalPProductEBankDefs.lean`, `EBank01..16.lean` (`8` `eSub_eq` lemmas each),
       and `EBank.lean`: hex-packed `List ℕ` rank groups across all five shapes `{0, 1, 2, 4, 5}`
       (`role ∈ {0, 1, 2}`, `k ≤ 8`, `m ≤ 4`: `234` active groups, `5,138` edges) and zero-`rw`
       assembly of `sharedEBank_eq`. The V2 data modules for loads 9 through 27 import
       `Uniform2752FinalPProductEBankDefs` directly. Their receipts use the shared bank
       definition and do not need the separate proof of the bank equality.
   - **Shared per-load guard banks (`3` modules per load `q ∈ {7..27}`, shared between `u = 16` and `u = 32`):**
     - `src/Uniform2752FinalPProductGBankQ{q}{Defs,A,B}.lean`.
   - **Per-cell escape-radius `NatBank` (`radBank{q}_{u}`):**
     - Each cell's `Defs.lean` materializes all reachable `radius[j, k, m]` (`j ≤ 10`, `k ≤ 8`,
       all `m = 0..q - k`, including `m ≥ 5` discarded-term queries) into a depth-`12`
       `NatBank` (`radBank{q}_{u}`, kernel-checked via `radSub_eq_0..15` / `radBank{q}_{u}_eq`),
       providing `O(1)` 12-step binary `rad{q}_{u}` lookups in the kernel independent of `q`.
   - **Per-cell packages:**
     - `q ≤ 8` (`(7, 16)`, `(8, 16)`): 5-module `CellTableC` package
       `src/Uniform2752FinalPProductCell{q}_16{Defs,StepA,StepB,StepC,Data}.lean` plus additive
       zero-`decide` V2 upgrade `src/Uniform2752FinalPProductCell{q}_16V2.lean` exporting
       `Oe{q}_16`, `roundOffers_Oe{q}_16`, `hOe{q}_16`, and unconditional
       `cellTableV2_{q}_16 : Reentry.CellTableCV2 0 {q - 1}`.
     - `q ≥ 9` (`37` cells: `q = 9..27` at `u = 16`, `q = 9..26` at `u = 32`): 16-module
       `CellTableCV2` package
       `src/Uniform2752FinalPProductCell{q}_{u}{Defs,StepA,StepB1,StepB1b,StepB2a,StepB2,StepC1,StepC,StepD1,StepD,StepE1,StepE,StepF1,StepF,StepG,Data}.lean`
       (`StepA`: blocks `0..2`; `StepB1/B1b/B2a/B2`: quarters of block `3` `cSub` sub-banks +
       `step_block_3`; `StepC1/C`: blocks `4, 5`; `StepD1/D`: blocks `6, 7`; `StepE1/E`:
       blocks `8, 9`; `StepF1/F`: halves of block `10` `cSub` sub-banks + `step_block_10`;
       `StepG`: `gBankQ{q}_eq` + `radBank{q}_{u}_eq` + `wf_ok_all` + `guard_ok`; `Data`:
       `roundOffers_Oe{q}_{u}`, `hOe{q}_{u}`,
       `receipt{q}_{u} : Receipt {q} V{q}_{u} (roundOffers Oe{q}_{u}) G{q}_{u}`,
       `cellTableV2_{q}_{u}Of`, `cellTableV2_{q}_{u}`, and `cellTable{q}_{u} := (cellTableV2_{q}_{u} hscalar).toC`),
       capping every module at `≤ 248,036` shifts and `≤ 64` states per `step_fast` slice (`≤ 32`
       states per `guard_ok` slice) so peak RAM stays `< 11 GB` across all `q = 9..27`.

## Open Status-(c) Inputs at `CellTableCV2`

- In `CellTableCV2 k i`, `O := roundOffers Oe` and `Cst := CstPhysV2 k q Oe` are pinned
  automatically (`CellTableCV2.toC`), and `hOe : OffersOK q Oe` is proved unconditionally from
  `Receipt.wt` (`offersOK_of_receipt`). Thus `q ≤ 8` cells (`(7, 16)`, `(8, 16)`) take **zero**
  open parameters at `CellTableCV2` (`hfeeAt`, `M`, and `rootCost` enter at `CellTableCV2.bounds`).
- **Named open hypothesis for `q ≥ 9` cells (`37` cells: `q = 9..27` at `u = 16`, `q = 9..26` at `u = 32`):**
  For `q ≥ 9`, store roots cover `k' ≤ 8` (`st := fun j : Fin q => j.val < 8`) and roots
  `k' = j.val + 1 ≥ 9` (`¬ (j.val < 8)`) use the scalar readout
  `L j r = scalar0 (j.val + 1) / (u * 2^244)`. Because `CellTableCV2` stores `scalarLane` as a
  structure field, `cellTableV2_{q}_{u}Of` and `cellTableV2_{q}_{u}` take the single named
  status-(c) OPEN hypothesis `hscalar : ScalarRootBound k ν Z L{q}_{u}` (`ProductCellCommon.lean`):
  `∀ j : Fin q, ¬ (j.val < 8) → (ν j).ev (Z j) ≤ Load.unitCap k * L{q}_{u} j 0`
  (from which `scalarLane_of_bound` discharges `CellTableCV2.scalarLane` across all lanes `r ≤ 48`
  via `Moment.fee θ x ≤ x`).

## Recorded Build Metrics Log

| Batch | Cell / Package | Modules | Measured Lean CPU Time | Peak RAM / Module | Status |
|---|---|---:|---|---|---|
| `a45` | `(6, 16)` standalone | 12 | `Data`: 360 s (`Defs` ~27 s) | `Defs`: 7.8 GB; `GBankA/B`: 6.9 GB; `EBankA1..B4`: 6.9 GB; `Data`: 11.9 GB | On `main` (`aaa0cc547b`) |
| `a46` | Shared `Common` + `EBank01..16` + `GBankQ7..8` + `(7, 16)` + `(8, 16)` | 35 | built clean (standard axioms) | peak `12.3 GB` (`StepC`) | Foundation on `main` (`e4e4a3b624`); cells `(7, 16)`, `(8, 16)` refreshed in `a47r` |
| `a47` | `CommonV2` + `(7, 16)`/`(8, 16)` V2 wrappers + `GBankQ9..11` + `(9..11, 16)` & `(9..11, 32)` | 72 | built clean (standard axioms) | pre-split peak `15.6 GB` (`StepF`, `q=11`), `13.9 GB` (`q=10`), `StepD/E` `13.6 GB` | `CommonV2`, `V2` wrappers, `GBankQ9..11` on `main` (`3b8f93ffba`); cells `9..11` refreshed in `a47r` |
| `a47r` | Full-`m` `radBank` + `< 11 GB` split refresh for `(7, 16)`, `(8, 16)`, and `(9..11, 16)` & `(9..11, 32)` | 108 | built clean (standard axioms) | peak `10.4 GB` (`radBank` + `≤ 64`-state slices + `≤ 248k` shifts/module) | On `main` (`1488b6dd2e`) |
| `a48` | `GBankQ12..14` + `(12..14, 16)` & `(12..14, 32)` | 105 | built clean (lead, 26 Dec; peak 10.3 GB for the pair) | target `< 11 GB` (`radBank` + `≤ 64`-state slices + `≤ 248k` shifts/module) | on main |
| `a49` | `GBankQ15..17` + `(15..17, 16)` & `(15..17, 32)` | 105 | built clean (lead, 26 Dec; peak 10.3 GB for the pair) | target `< 11 GB` (`radBank` + `≤ 64`-state slices + `≤ 248k` shifts/module) | on main |
| `a50` | `GBankQ18..20` + `(18..20, 16)` & `(18..20, 32)` | 105 | pending lead build | target `< 11 GB` (`radBank` + `≤ 64`-state slices + `≤ 248k` shifts/module) | staged in `a50` |
| `a51` | `GBankQ21..23` + `(21..23, 16)` & `(21..23, 32)` | 105 | pending lead build | target `< 11 GB` (`radBank` + `≤ 64`-state slices + `≤ 248k` shifts/module) | staged in `a51` |
| `a52` | `GBankQ24..27` + `(24..26, 16)` & `(24..26, 32)` + `(27, 16)` | 124 | pending lead build | target `< 11 GB` (`radBank` + `≤ 64`-state slices + `≤ 248k` shifts/module) | staged in `a52` |
