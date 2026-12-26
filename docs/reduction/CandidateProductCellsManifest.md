# Product Cell Tables Manifest Notes (`Band.fields`, 40 Cells)

Status: generated data and kernel-checked `Product.Receipt` / `Reentry.CellTableCV2` certificates
for the 40 Product cells (`u = 16, q = 6..27` and `u = 32, q = 9..26`), keeping each Lean module
under ~12 GB peak memory.

## Module Architecture

1. **Cell `(6, 16)` (standalone pilot, on `main`):**
   - `generators/CandidateProductCell6_16.py`, `tools/test_candidate_product_cell6_16.py`,
     `data/CandidateProductCell6_16.sha256`, and the 12 modules
     `src/Uniform2752FinalPProductCell6_16{Defs,GBankA,GBankB,EBankA1..A4,EBankB1..B4,Data}.lean`.

2. **Remaining 39 Product cells (`generators/CandidateProductCells.py`):**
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
       assembly of `sharedEBank_eq`.
   - **Shared per-load guard banks (`3` modules per load `q ∈ {7..27}`, shared between `u = 16` and `u = 32`):**
     - `src/Uniform2752FinalPProductGBankQ{q}{Defs,A,B}.lean`.
   - **Per-cell packages:**
     - `q ≤ 8` (`(7, 16)`, `(8, 16)`): 5-module `CellTableC` package
       `src/Uniform2752FinalPProductCell{q}_16{Defs,StepA,StepB,StepC,Data}.lean` plus additive
       zero-`decide` V2 upgrade `src/Uniform2752FinalPProductCell{q}_16V2.lean` exporting
       `Oe{q}_16`, `roundOffers_Oe{q}_16`, `hOe{q}_16`, and unconditional
       `cellTableV2_{q}_16 : Reentry.CellTableCV2 0 {q - 1}`.
     - `q ≥ 9` (`37` cells: `q = 9..27` at `u = 16`, `q = 9..26` at `u = 32`): 10-module
       `CellTableCV2` package `src/Uniform2752FinalPProductCell{q}_{u}{Defs,StepA,StepB1,StepB2,StepC,StepD,StepE,StepF,StepG,Data}.lean`
       (`StepA`: blocks `0..2`; `StepB1`: first half of block `3` `cSub` sub-banks; `StepB2`:
       second half of block `3` `cSub` sub-banks + `step_block_3`; `StepC`: blocks `4..5`;
       `StepD`: blocks `6..7`; `StepE`: blocks `8..9`; `StepF`: block `10`; `StepG`:
       `gBankQ{q}_eq` + `wf_ok_all` + `guard_ok`; `Data`: `roundOffers_Oe{q}_{u}`, `hOe{q}_{u}`,
       `receipt{q}_{u} : Receipt {q} V{q}_{u} (roundOffers Oe{q}_{u}) G{q}_{u}`,
       `cellTableV2_{q}_{u}Of`, `cellTableV2_{q}_{u}`, and `cellTable{q}_{u} := (cellTableV2_{q}_{u} hscalar).toC`),
       capping every `Step` module at `≤ 442,756` shifts and isolating `wf_ok_all + guard_ok`
       in `StepG` so every module stays `< 12 GB` across all `q = 9..27`.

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
| `a46` | Shared `Common` + `EBank01..16` + `GBankQ7..8` + `(7, 16)` + `(8, 16)` | 35 | built clean (standard axioms) | peak `12.3 GB` (`StepC`) | On `main` (`e4e4a3b624`) |
| `a47` | `CommonV2` + `(7, 16)`/`(8, 16)` V2 wrappers + `GBankQ9..11` + `(9..11, 16)` & `(9..11, 32)` | 72 | pending lead build | target `< 11.5 GB` (`≤ 443k` shifts/module + isolated `StepG` `wf/guard`) | staged in `a47` |
