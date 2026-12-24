# What an Incomplete row is made of

**Target.** This note concerns checklist item 2.1.5, the `incomplete` price line, which the 2,753 line and the 2,752 candidate both keep ([CHECKLIST.md](CHECKLIST.md), item 2.1.5). Terms: [docs/GLOSSARY.md](GLOSSARY.md).

This note lists every stored input of one row of the Incomplete line (D2, 482 μG; 482 is the quote for the 2,753 line, the batched target on `main` is 508.13: docs/SKELETON.md:685), as read from `pack_join_incomp.py` (not in the public tree, nor are the other `pack_join_incomp_*.py` scripts named below). It is the size of the job behind the hypothesis `incomplete : totalCost gapRows ≤ p.gap` of [physicalLow](../src/Uniform2754ChainPhysicalInvoiceSplit.lean). Nothing here is proved. Counts marked *measured* were computed from the scripts; the rest are read from the source.

## The row

`run` writes one row per (width, load q, first failure t): 84 (width, q) pairs and t = 2…31, 2,520 rows in `pack_join_incomp.csv` (more than the 2,025 cells of [IncompleteRowsSound.md](IncompleteRowsSound.md): 84 matches 3 widths × 28 loads, q = 1…28, the full index `Fin 3 → Fin 28` of `GapData` in `src/Uniform2754IncompleteRowsSound.lean:186`, and t = 2…31 are the dates of `Ordinary2754.interior`, `src/Uniform2754OrdinarySplit.lean:11-12`; the Lean obligation `IncompleteRowsSound` covers only q ≥ 4 and t ≤ 28, so 495 of these rows are outside it; the match of 84 with 3 × 28 is by count, since `pack_join_incomp.py` is not public). A row is `calc(u, q, t, A)`, where A is the prefix moment vector of the cell. For each gap length l up to `gap(q, t + 11)` it takes the smaller of two branches and doubles it:

* the tilt branch, `long(q, t, m, l)` against `premium(p, 0)`;
* for l ≤ 8 and t > 1, the second-forest branch: the sum over degrees k of `forest(q, t, l)[k]` times `mass(l, k)`.

Both branches read the suffix through `rates(q, t)`, a list of alternatives, one per cut that applies to t. Every use is `min over the alternatives of dot(rate row, vector)`.

## The suffix tables (what the fold theorems cover)

| Cut | Source | Depends on | Distinct tables | Lean |
|---|---|---|---:|---|
| 28 | `data28_28.bin` through `wave(28)` | nothing (one vector) | 1 | `IncompleteClosed29.entry28_closed`, table `E28` |
| 32 | `data28_32.bin` through `wave(32)` | nothing (one vector) | 1 | `IncompleteClosed29.entry32_closed`, table `E32` |
| 36 | `end{a}_{e}.npy`, `pack_join_incomp_end.py` | a = 0…8, node e ∈ {4, 6, 7, 8} | 36 | stated as a fold (`IncompleteEndFold.chain36`), no table |
| 40 | `short{a}_{e}.npy`, `pack_join_incomp_short.py` | a = 0…5, four nodes | 24 | stated as a fold (`IncompleteEndFold.chain40`), no table |
| 44 | closed form in the invoice | a = 0…8, four nodes | 0 | `IncompleteEndFold.cut44`, no table |

Here a = t + 22 − cut. Rows do not own folds: the two `wave` vectors serve every row, and a row only changes the entry weights. The end tables do not share. Their eleven position prices are not a monomial in the two degrees, and a single upper envelope over the four nodes inflates the marked entries by a median factor of 2.4 to 350 (*measured* for a = 0, 2, 4, 6, 8 with the source binary). Cuts 36, 40 and 44 are the only alternatives for t ≥ 19, and cut 44 the only one for t ≥ 24.

The seed of the two `wave` folds and the capacity function they read are closed in Lean, with these links to the rest of the chain: `IncompleteSeedLink.seed_terminal`, `IncompleteCapLink.cap_capacity`, `IncompleteFeesLink.fees_eq`. Two links stay named: `SeedVirtual29` and `IncompleteProcessFold`.

## The five families of stored inputs outside the suffix

| Family | Source script | Stored as | Size | Certified by |
|---|---|---|---|---|
| Markers (second forest) | `pack_join_incomp_marks.py`, C++ from `forced_marks.py` | `ma.keys`, `ma.bin` | 517 records of 4 × 29 × 29 values, 1,739,188 numbers (*measured*) | Python audit only (`Uniform2754ChainRimPostLagGapAudit.py`: 8,668 marker inequalities, 59,972 unmarked coefficients). No Lean. |
| Tilt | `pack_join_incomp_tilt.py` | `tilt_m_p_x_e` files, read into `T[m, l]` | lengths 9…36, three (x, e) nodes per entry; file count not measured | No Lean. The factor `ex(5V / 2^J)` uses `tighter` from `pack_join_loss.py`. |
| Primary first forest | `pack_join_incomp_edge.py` (`edge`, `degree`, `alias`) | `edge_*`, `degree_*`, `alias_*` files, read into `E`, `C`, `A` | keyed by (minimum generation, reuse cap, length); count not measured | No Lean. |
| Stage moments | D1 prefix output | `stage_moments.csv` | 3,696 rows of 29 moments A0…A28 | No Lean. The script adds a factor 1.000002 and 2⁻⁵⁵⁰. The comparison with the D1 prefix is `Uniform2754ChainRimPostLagGapScale.py`. |
| Phase and path | `pack_join_phase.py` (`path`, `holes`), `pack_join_loss.py` (`tighter`, `sweep`), and `phase`, `reach`, `step` in `pack_join_incomp.py` | closed forms in (q, t, r) | no stored table | Transcribed in Lean and kernel-checked against the source values for q = 4…28 (judeallred-f1): `IncompletePhaseLoss` (`sweep`, `tighter`; `lev_q`, `tight_q`), `IncompletePhase` (`holes`, `step`, `reach`, `phase` as exact dyadics; `holes_q`, `phase_q`), `IncompletePath` (`path`, with `send` and `T` of `gap26_path.py` over the stored Uniform12 specs; `send_val`, `tRet_val`, `path_q`). Not transcribed: the final upward rounding to binary64 of `phase` and of `path(q, t)[0]`. What the values bound stays the named inputs `SweepIsCount`, `PhaseIsBound`, `PathIsBound`, and the stored specs are the named input `SpecsAreUniform12`. `Alias29WaveSpan.span` certifies `deep_shapes.cap` and `total` only. `sweep` and `tighter` are sharper: for q = 4…28, `sweep` differs from `total` at 1,075 of 1,125 levels and `tighter` from `cap` at 5,307 of 12,375 points (*measured*). |

All stored values are binary64 rounded upward. A Lean row would need each as an exact stored table.

## Arithmetic of the row assembly

*Measured* from the key sets for q = 4…28, t = 2…31:

* 43,210 uses of a marker key in `forest`, each a sum over at most 27 markers of a minimum over at most 6 alternatives of a 29-term product sum: at most about 2 × 10⁸ products.
* 12,727 (q, t, l) tilt terms.

This is small next to the tables it reads. An estimate, not a measurement: 1 to 3 hours of kernel time for the assembly, once every input above exists as a checked table.

## What a proof of the row needs

1. The 60 end tables at cuts 36 and 40 and the closed form at 44, in the manner of `E28` and `E32`. Measured cost of the two that exist: 11 minutes of kernel time for the cut-32 step and 16.5 minutes for the cut-28 entry. No end table has been built, so their cost is unknown; if each costs as much as a `wave` fold, the 60 take 15 to 25 hours.
2. The five families above, each either derived in Lean or taken as a named input.
3. The physical half, `IncompleteProcessFold`: that the probability of `gapAt` is at most the row. This is the ownership argument of [GapOwnership](archive/Uniform2754ChainRimPostLagGapOwnership.md), on paper only. The Lean side has the geometry ([gapControl](../src/Uniform2754OrdinaryGap.lean)) and no probability statement.

## A closed form for the end tables

The seed `IncompleteSeedForm.virt` is the same last-eight calculation at one fixed set of prices, and its closed form shows what the end tables would need. Not built or tested.

* The position prices. An end table takes eleven pairs: unmarked uᵢ = 2^max(0, a − i) and marked uᵢ · 2^(−rᵢ/8), with rᵢ = e · max(0, i − a) + (8 − e) · min(2, max(0, a − i)). The marked prices are eighth roots, so Lean needs a stored upper rational for each, with the check z⁸ ≥ the radicand. `IncompleteEndFold` already takes them as a parameter.
* The atoms. In the seed an atom is four numbers (a, b, x, y), because every fresh label has one price. With position prices the fresh factor x + yX becomes a sum over the positions of a count times a price. The counts per (word, mask, position) do not depend on (a, e) and can be stored once.
* A second degree. The tables keep the number of marked labels as a degree, so the fresh factor is (x_u + x_m M) + (y_u + y_m M) X with a formal M. Every later stage (the powers, the fee stage, the product of the two window polynomials, the repair series) gains that degree.
* No sharing follows. The prices enter through the two linear forms of each atom, before the powers are taken, so everything after the atoms is redone per (a, e). The seed's stages cost 17 minutes of kernel time for one price set and one degree; a closed form per end table costs at least that, times the factor for the M degree. It is not obviously cheaper than the fold.

## SeedVirtual29: the measured design

The stored tables of the alias pin chain stop at 28 labels: 2,175 book lines with k + j ≤ 28, the second-stage memo with index sum ≤ 28, 435 results. `fullEq8` holds for every (k, h) and every valid book, and the book and the memos fall back to the functions they tabulate, so `stageF book8 previous k h 0 = full book8 k h` for all (k, h) (from `finalMemo` and `Memo.sound`).

Evaluating the diagonal by that fallback inside one kernel check does not fit in memory. A raw `FastEnd.evaluate` takes about 1.2 s, but each raw book line evaluated inside one declaration keeps about 0.33 GB of kernel cache (*measured*: one line 0.95 GB, five lines 2.27 GB), and one diagonal cell reaches up to 150 raw lines.

What fits is an extension in the style of the existing tables, one declaration per item: 150 book lines with k + j = 29, each valid by its own check; a book that forks to `book8` and the new lines; 150 second-stage memo entries of index sum 29; the tail and sign entries at 29; 30 results. About 330 declarations, checkable only in a tree with the generated tables. A draft of the final step (the fallback identity and the link from one checked cell to `table8`) exists outside the tree.
