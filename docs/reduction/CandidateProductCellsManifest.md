# Product Cell Tables Manifest Notes (`Band.fields`, 40 Cells)

Status: generated data and kernel-checked `Product.Receipt` certificates for the 40 Product cells
(`u = 16, q = 6..27` and `u = 32, q = 9..26`), targeting ~8 GB peak memory per Lean module.

## Module Architecture

1. **Cell `(6, 16)` (standalone pilot, on `main`):**
   - `generators/CandidateProductCell6_16.py`, `tools/test_candidate_product_cell6_16.py`,
     `data/CandidateProductCell6_16.sha256`, and the 12 modules
     `src/Uniform2752FinalPProductCell6_16{Defs,GBankA,GBankB,EBankA1..A4,EBankB1..B4,Data}.lean`.

2. **Remaining 39 Product cells (`generators/CandidateProductCells.py`):**
   - **Shared foundation (`19` Lean modules, built once for all 39 cells):**
     - `src/Uniform2752FinalPProductCellCommon.lean`: shared bank types (including sparse
       `PairBank.empty`), `eval%`-materialized `Mix.State` rank banks for `capN = min(q, 9) ∈ {6, 7, 8, 9}`,
       general-`q` guard evaluator, hex-packed `CompactEdge` unpacker, general-`(q, u)` `rawOffers`,
       contract-memoized `cBank` bridge `checkStepFast_to_checkStep`, polymorphic
       `receiptOfCellChecks`, concrete root-fiber carriers `(CCell, νCell, ZCell, hZCell)`,
       named status-(c) open hypothesis `ScalarRootBound`, and `CellTableC` builders.
     - `src/Uniform2752FinalPProductEBankDefs.lean`, `EBank01..16.lean` (`8` `eSub_eq` lemmas each),
       and `EBank.lean`: hex-packed `List ℕ` rank groups across all five shapes `{0, 1, 2, 4, 5}`
       (`role ∈ {0, 1, 2}`, `k ≤ 8`, `m ≤ 4`: `234` active groups, `5,138` edges) and zero-`rw`
       assembly of `sharedEBank_eq`.
   - **Shared per-load guard banks (`3` modules per load `q ∈ {7..27}`, shared between `u = 16` and `u = 32`):**
     - `src/Uniform2752FinalPProductGBankQ{q}{Defs,A,B}.lean`.
   - **Per-cell package (`5` modules per cell `(q, u)`):**
     - `src/Uniform2752FinalPProductCell{q}_{u}{Defs,StepA,StepB,StepC,Data}.lean`
       (`StepA`: blocks `0..3`; `StepB`: blocks `4..7`; `StepC`: blocks `8..10` + `wf_ok_all` +
       `guard_ok`; `Data`: `receipt{q}_{u}`, `cellTable{q}_{u}Of`, `cellTable{q}_{u}`).

## Open Status-(c) Inputs at `CellTableC`

- Every cell's `cellTable{q}_{u}` takes `Cst : Reentry.PPage` (status (c), OPEN), and
  `CellTableC.toData` takes `hfeeAt`, `M`, and `rootCost` (status (c), OPEN).
- **Named open hypothesis for `q ≥ 9` cells (`37` cells: `q = 9..27` at `u = 16`, `q = 9..26` at `u = 32`):**
  For `q ≤ 8` (`(6, 16)`, `(7, 16)`, `(8, 16)`), every root multiplicity `k' = j.val + 1 ∈ {1..q}`
  is a store root (`st := fun _ => True`), so `CellTableC.scalarLane` is vacuous and no extra
  hypothesis is taken.
  For `q ≥ 9`, store roots cover `k' ≤ 8` (`st := fun j : Fin q => j.val < 8`) and roots
  `k' = j.val + 1 ≥ 9` (`¬ (j.val < 8)`) use the scalar readout
  `L j r = scalar0 (j.val + 1) / (u * 2^244)`. Because `CellTableC` stores `scalarLane` as a
  structure field rather than an argument of `CellTableC.toData`, `cellTable{q}_{u}Of` and
  `cellTable{q}_{u}` take the named status-(c) OPEN hypothesis
  `hscalar : ScalarRootBound k ν Z L{q}_{u}` (`ProductCellCommon.lean`):
  `∀ j : Fin q, ¬ (j.val < 8) → (ν j).ev (Z j) ≤ Load.unitCap k * L{q}_{u} j 0`
  (from which `scalarLane_of_bound` discharges `CellTableC.scalarLane` across all lanes `r ≤ 48`
  via `Moment.fee θ x ≤ x`).

## Recorded Build Metrics Log

| Batch | Cell / Package | Modules | Measured Lean CPU Time | Peak RAM / Module | Status |
|---|---|---:|---|---|---|
| `a45` | `(6, 16)` standalone | 12 | `Data`: 360 s (`Defs` ~27 s) | `Defs`: 7.8 GB; `GBankA/B`: 6.9 GB; `EBankA1..B4`: 6.9 GB; `Data`: 11.9 GB | On `main` (`aaa0cc547b`) |
| `a46` | Shared `Common` + `EBank01..16` + `GBankQ7..8` + `(7, 16)` + `(8, 16)` | 35 | pending lead build | target ~6.9–8.5 GB (`Step` split into `StepA/B/C`) | staged in `a46` |
