# Late direct price: closure of `Complete.highLoads` on bramcohen/w6-late-assembly (abba8a4bd)

Read from the git objects of that branch; nothing was built. Script: import closure from `Uniform2754ChainLateProofSatHighLoads` (2,867 bytes, imports 22 `SatN<n>Fees`, n = 7..28).

## 1. Closure
10,272 modules, 827,362,366 bytes. Of these 2,339 are `ChainLateProofSat*` modules (about 800 MB); the other 7,929 modules (25.8 MB) are hand-written or shared (Alias29, Prefix, Ordered, ...), and most of them are on main.

## 2. Generated modules by kind (count, bytes)
| kind | count | bytes | header |
|---|---:|---:|---|
| `SatN<n>W<w>B<b>Plan` | 440 | 514,486,502 | generators/sat/full.py |
| `SatN<n>W<w>B<b>Data` | 462 | 183,802,106 | full.py |
| `SatN<n>L<l>` | 110 | 38,097,847 | full.py |
| `SatN<n>Catalog<c>` | 66 | 37,764,230 | full.py |
| `SatN<n>W<w>B<b>Rows` | 440 | 15,072,256 | full.py |
| `SatTail<n>` | 11 | 6,418,465 | generators/late_product/tail.py (from Alias29Alphabet.last) |
| `SatRates<m>` | 6 | 3,555,175 | full.py |
| `SatN<n>W<w>B<b>Step` | 462 | 960,990 | full.py |
| `SatN<n>L<l>U<u>` | 154 | 942,274 | full.py |
| `SatN<n>W<w>Bound` | 66 | 172,498 | full.py |
| `SatN<n>Fees` | 22 | 42,720 | full.py |
| `SatN<n>Bills` | 22 | 25,469 | full.py |
| `SatRates<m>Read` | 6 | 22,615 | full.py |
| about 70 single hand-written modules (Bill, Rows, Roots, Direct, Store, Step, Table, ...) | 70 | ~0.25 MB | none |

Excluded-table rules (tables/README.md): none of these modules is in `tables/EXCLUDED.csv` of main or of w6, because they are outside main's 55-root closure. By the rules they would be: (a) header names a generator: every generated kind above; (c) over 200 KB: 763 modules, 763,251,418 bytes (Plan 374, Data 261, L 64, Catalog 52, Tail 8, Rates 3, plus `Alias29CachedRows` 1,029,074). Density (b) was not computed. So about 2,330 modules are tables by rule a, and 763 of them are over the size line; the three families carrying nearly all bytes are Plan, Data and L.

## 3. Generator files needed
`generators/sat/`: `full.py` (driver), `emit.py`, `table.py`, `terminal.py`, `terms.py`, `index.py`, `layout.py`, `connect.py`, `catalog.py`, `finish.py`, `archive.py`, `propose.cpp`, `unpack.cpp`, `CensusExport.lean`, manifests `inputs.sha256`, `outputs.sha256`, `CHECKS.md`. `generators/late_product/`: `rategen.cpp`, `terms.py` (PYTHONPATH), `tail.py`. Tools: C++17 with GMP/GMPXX, python3, lean at the repository version. Not checked: whether `full.py` imports further files in `generators/`.

## 4. Order (from the import graph and the README of generators/sat)
1. `late_product/rategen` and `sat/unpack`, per m = 0..5: `SatRates<m>` (6) and `SatRates<m>Read` (6).
2. `CensusExport.lean`, then per n = 7..28: `terminal.py` writes `CensusFrames<n>.lean`, lean compiles it, `terminal.py --log` reads back (22 compiles; the terminal modules are existing modules, the CensusFrames files are scratch).
3. `propose` then `values` and `archive.py proposals`, checked against `inputs.sha256`.
4. `late_product/tail.py`: `SatTail<n>` (11) and its raw/data helpers.
5. `full.py` emits, in dependency order: `SatN<n>L<l>` (110), `SatN<n>L<l>U<u>` (154), `SatN<n>W<w>B<b>Data` (462), `Plan` (440), `Catalog<c>` (66), `Bills` (22), `Rows` (440), `Step` (462), `W<w>Bound` (66), `Fees` (22).
6. `SatHighLoads` (1), then `DpDirectLow` (lowLoads) and `DpWeightedFinal`.
Total generated modules to build: 2,339 Sat modules plus whatever hand-written support is not yet built (about 70 single modules in the Sat namespace).
Expected cost per step is not known to me: Plan modules average 1.17 MB each, which is the heavy part; no timings exist in what I read.

## 5. The low premise (loads 3 to 6)
Supplied. `weightedDirect_of_high` (Uniform2754ChainLateProofDpDirectLow:54, w6) takes only the high-load hypothesis; `lowLoads` (same file, line ~25) proves the 12 bounds `∑ p, PooledRows.charge k i p ≤ directTicks k i` for 3 ≤ i+1 ≤ 6, k < 3, by `directTicks … = literal` (`decide +kernel`) then one of twelve existing theorems: Trace3U16/32/64 (load 3), Roll4U16, Simple4U32/64 (load 4), Middle5U16, LeanOnly5U32/64 (load 5), RollSix, LeanOnly6U32/64 (load 6), each applied at 16. The imported modules (`ChainPrefixProof…Total`, `RollFour`, `QuickTotal`) exist on main, on bramcohen/amine and on w6 with identical sizes. The values 78, 6, 1, 745299, 39544, 320, 3870819, 596996, 8515, 8189112, 2774833, 109062 equal the `EARLY` table of `generators/Uniform2754ChainLateProofDpDirectFees.py`. `DpDirectLow` itself is on w6 only (not on main or amine). `Ordered.Census.totalRollSix`, `totalRoll4U16` etc. were not opened: their names are as given in the file.
