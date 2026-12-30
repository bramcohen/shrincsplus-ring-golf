# Interior band shards: status notes

State of branch `bramcohen/opus-h1-band6` (base: worker 9's `bramcohen/w9-price-args`).

## Done (one-file checked, standard axioms)

| Module | Content |
|---|---|
| `Uniform2752InteriorBandTariffLit{r}c{c}` (48) | Literal tariffs of the 48 representative (load, coverage) pairs of `InteriorTariffShare2752.py`; `L{c}_eq : tariff TK r c = L{c}`. |
| `Uniform2752InteriorBandTariffForm{r}c{c}` (48) | Merged fees `M`, `M_eq : merge L.fees = M`; grouped descriptor `G`, `G_eq : group ⟨M, L.columns⟩ = G`. All 48 merge to 93, 87, 82 or 77 fee terms. |
| `Uniform2752InteriorBandLoadCert` | `Load` (coverage, tariffs, merged fees, descriptors), `Load.Ok`, `ratesL L k c := ratesA RK PK (inputsM L k c) L.D`, `ratesL_eq : ratesL L k c = rates RK PK (inputsL L k c)`. |
| `Uniform2752InteriorBandLoadEval` | `Agrees L q`, `inputsL_eq : inputsL L k c = bandRateInputs k q c`, `evalA_eq : evalA L k q c prev = evalBand k q c prev` (unconditional). |
| `Uniform2752InteriorBandLoad21`, `Uniform2752InteriorBandLoadAgree21` | Load 21: coverage by kernel evaluation, tariffs through `representative_eq`. |
| `Uniform2752InteriorBandCapsLit` | `caps_eq : capsOf q (Wave.Books.capsOf q) = capsLit q` for 4 ≤ q ≤ 28, one kernel check per load. |

`docs/reduction/scripts/Uniform2752InteriorBandShardGen.py` writes the load modules (`--load`) and counts the bands (`--count`: 9,704).

## Measured on band 0 of (k, q) = (0, 21)

* `ratesL`, fully forced: 3.71 s kernel, about 0.7 GB above the 5.7 GB import baseline.
* `evalA`: passes 9.5 GB after 129 s. `blockSrc` of block 10 alone does too.
* `tab b s d = Core.masks …` costs 1.18 s (`tab 10 0 0`), 1.32 s (`tab 2 0 0`) and 4.44 s (`tab 0 0 0`) at empty support. `coreIn 10 xs 0 33 0` with the band's own support fails after 8.1 s with "(kernel) excessive memory consumption detected".
* The 192 word-law tables (4 books × 48 (support, day) pairs) of the Python Fold come to 226.6 MB as decimal literals: book 0 189.6 MB, book 1 19.8 MB, books 2 and 3 8.5 MB each. Script: `Uniform2752InteriorBandMaskSize.py`, output sha256 `36eee74013203b3075fad959ddc921004034ec41e770dc7b265c618c341cd752`. Section 4.3 item 1 of InteriorJointClosure2752 estimates under 350 KB.

The rates side is solved. The matrix side needs a new evaluation design.

## MISSING

* **Matrix evaluation per band.** The reference `blockSrc` cannot run in the kernel, and the literal mask tables fail the size gate.
* **H rows H[B,f,z] for q ≠ 21.** They exist only in Python: `Uniform2752InteriorGrid.table(q, False, False)`, rows r = 0…2q+4 of 3 × 7 entries. Bucket B is from `endpoints(q, False)`, and its upper endpoint R is the bucket end. Each entry is the componentwise maximum over `original(q, R)` and the EXTRA samples. A Lean literal exists only for q = 21 (`ordinary21` in `Uniform2752InteriorBandInputsData`). `HTable_q4..q28` of section 4.3 is on no branch.
* **The r → (B, R) lookup in Lean.**
* **The short side A of J3.** The symbolic column bounds `extra{col}_le` (`Uniform2752InteriorBandSieveBoundAll`) and `extra_le` are proved on main. The numeric bound Σ col∈C Σ i ≤ 5 ⌈extraRef … / D(i)⌉ ≤ U·A for each (q, R, h, f, z) is not written.
* **The J3 second inequality** 256·U·(L+A) ≤ 257·H[B,f,z]. It needs the H rows and A.

The H rows, the lookup and A wait for the matrix design, which sits on the same side.

## Packed J3 benchmark (worker 2's J3Packed2752, bramcohen/w2-j3-packed e01ea5beca)

Modules: Uniform2752InteriorBandMaskSlice (one (c, m) slice of Core.masks by the direct
formula of J3Packed2752 section 2) and Uniform2752InteriorBandPackedOp (`packed` of the
script: law spreading at base 2^896, cap cuts, charge splits, tail Horner; `packedL` reads
pre-spread law rows). Every probe compared a kernel result against the Python Fold or
J3Packed2752 output by decide +kernel; all matched. Times are kernel plus elaboration per
theorem from trace.profiler; peaks are the whole file's.

| Probe | Time |
|---|---:|
| Slice, max profiles (book 2, support 15, Python day 0, c 3, m 4, 9 h) | 1.38 s |
| Slice, max exits (book 0, c 28, m 0, 19 h) | 0.34 s |
| Operator, tables spread inside the call: book 0 plain / free | 1.40 / 1.14 s |
| same, book 1 plain / free / forced | 0.62 / 0.65 / 0.61 s |
| same, book 2 / book 3 plain (support 15) | 0.97 / 0.89 s |
| Law spreading alone, book 2, 100 rows | 1.26 s |
| Operator with cached law rows: book 0 / book 2 / book 3 | 0.63 / 0.16 / 0.17 s |
| of which core (weighted law sums; splits negligible): book 0 / 1 / 2 | 0.26 / 0.10 / 0.08 s |
| of which tail: book 1 / 2 (book 0 has none) | 0.035 / 0.025 s |
| Elaborating one shard's law rows as decimal literals | 14.5 to 26.8 s |

Band 0 of (0, 21) has 79 operator calls: book 0 ×3, book 1 ×12, book 2 ×44, book 3 ×20.
Spread per call it costs about 72 s; with cached law rows about 14.5 s (0.63·3 + 0.2·12 +
0.16·64), against t = 1 s in section 5. The census mean is 122 operators per band, so a
band-0-like cost puts the 9,704 bands at 39 to 60 thread-hours before rates. File peaks
stayed under 1 GB.
