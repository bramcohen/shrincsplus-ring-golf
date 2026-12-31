# Imported support at 2,752

**The guarded pass identifies 45,092 layout bytes of candidate
savings.** The 32,486,806 B allowance in the initial
[full estimate](FullScope2752.md) already discounted all support by
12.6/46.7. Subtracting another 45,092 B would count pruning twice.
The original dead3.json has zero module names in common with this
support, so it provides no direct deletion evidence.

| Slice | Files | Layout B before | Candidate dead B after layout |
|---|---:|---:|---:|
| All recorded clients have exact reference data | 160 | 17,088,231 | 45,092 |
| Missing reference data for file or client | 4,767 | 27,335,658 | unknown |
| Missing suppliers and initial patch allowance | — | 66,840 | unknown |

The first row falls from 17,283,695 to 17,233,603 raw B, removing
107 declarations across 13 modules and no whole files. After layout
17,043,139 B remain. Transfer the initial pruning rate to the two
unknown rows alone and the import forecast becomes **37,052,244 B**.
Keeping all unknown bytes gives 44,445,637 B. Neither case is a
validated build. Missing clients can also include future paper
proofs, so keep the original sources for reintegration.

## Largest edges

Rank the 4,927 support modules by layout B before declaration removal.
The first twenty sum to 15,423,487 B. All names below start with
`Uniform2752`. S abbreviates `InteriorBandSieve`. Each row gives one
witness, so replacing its consumer need not eliminate the module.
The roots are census citations. Their connection to the final
theorem remains to be checked in a linked build.

| Rank | Module suffix | B | Root declaration | Target in module |
|---:|---|---:|---|---|
| 1 | RetainedArithmetic | 5447777 | T.specOk | rates 1352 |
| 2 | RetainedDonor | 1444962 | T.specOk | donor 377 |
| 3 | SShortData | 888913 | F.HRef_le | slOf 42918 |
| 4 | SColGroups | 674911 | F.HRef_le | gL 25 |
| 5 | RetainedRankPacking | 624751 | T.specOk | Raw.tariff 3567 |
| 6 | SColData12 | 564796 | F.HRef_le | ok7c16 57 |
| 7 | SColData2 | 487665 | F.HRef_le | ok0c12 48 |
| 8 | SSetsData0 | 471946 | F.HRef_le | L0 17 |
| 9 | SSetsData1 | 469357 | F.HRef_le | L1 17 |
| 10 | SSetsData3 | 468082 | F.HRef_le | L16 71 |
| 11 | SSetsData4 | 466640 | F.HRef_le | L11 44 |
| 12 | SSetsData5 | 464449 | F.HRef_le | L12 44 |
| 13 | SSetsData2 | 464350 | F.HRef_le | L10 44 |
| 14 | SColData7 | 456096 | F.HRef_le | ok1c24 75 |
| 15 | SColData6 | 387512 | F.HRef_le | ok1c18 45 |
| 16 | SColData14 | 353420 | F.HRef_le | ok10c2 45 |
| 17 | LowTables1P3 | 353234 | L.childL | all9 34 |
| 18 | SColData15 | 334523 | F.HRef_le | ok12c0 45 |
| 19 | SBinsData4 | 301133 | F.HRef_le | rows 12 |
| 20 | SBinsData5 | 298970 | F.HRef_le | rows 12 |

* **T** is RetainedTransportCheck at 1b6c24256, rows 3.2.3.3.1–5.
  By source inspection, specOk at 40 uses Recorded.price from
  RetainedConcrete 6255, defined as `(rates e j b).tariff`.
  Its fastBill at 26 uses wireRows from LargeFirstReadTransportRows
  30, whose wireRow at 26 reads Recorded.donor. The data and
  arithmetic proofs share a file. Keeping rates alone need not
  retain all arithmetic proofs.
* **F** is RetainedFrontBound at 3ebc95883, under 3.2.3.1.
  The proof of sieve_le uses HRef_le at 132. HRef_le at 77
  invokes RetainedFrontExtraR30.HRef_le among other rates.
  The exact reference graph reaches the first fourteen sieve
  rows via extra_le_r, then the relevant BoundAll estimate.
  For the last two it reaches mainH_tab, mainH_eq, partialW,
  keyW and binsD. These are examples among multiple routes.
* **L** is LowTables1P6 at 9b5586cc3, row 7.8.5.5.2.1.
  By source inspection childL at 40 applies Cert.sound to c9
  and all9. Moving the import alone would lose this proof.

## Guard and replay

Use the frozen files of FullScope2752. Remove from new the
328 modules named by stage 5, leaving support. Match modules
to archived .ilean records by manifest name, source SHA-256 and
trace as in ilean_index.py. Use no guessed reference locations.
The original fallback to a different revision gave out-of-range
line offsets. Of 5,255 records, 2,653 match exactly.

In dead3.py (c8a4ae6e39260af2, minify.py 2bf34e5ebaa19eed)
substitute no reference file for each mismatch. Before the first
reachability pass mark every top-level declaration in the 370
direct roots and in the reflexive import closure of every mismatch.
Keep the ordinary module-level and implicit-use passes. The guard
works because a path from a missing client to a supplier starts
at that client and follows imports. By induction on path length
every such supplier is protected in the recorded graph. This
does not cover hidden edges or new clients. Omitting the guard
would flag 10,860,687 raw B, including 10,810,595 in the protected
region. Discard that estimate.

Run `python3 -I -B docs/reduction/scripts/FullScope2752.py DIR --support PATH/TO/dead3.json`.
In addition to the frozen inputs use the guarded output guarded.json,
checked.tsv and cuts. The checker pins the extracts, repeats the
protection walk and prints shortest recorded reference paths.
For checked.tsv emit each top-level node in index order, with
space-separated index, module, declaration name, one-based start,
exact flag and sorted unique outgoing indices from the graph before
implicit activation. For cuts emit eligible support names in sorted
order followed by the five per_module fields and the layout sizes
before and after applying the pass. Use LF and the same layout
proxy as new, stripping nested block comments up to eight rounds,
line comments and surrounding whitespace, skipping empty lines
and adding LF per retained line. This proxy is for accounting only.

The refreshed dead3.json at 06:18 UTC on December 31 has SHA-256
`96960b74958c11762397813307287bce39482737771453a7bcc9ce65f073eb67`.
Its 10195 module keys have zero overlap with all 5255 resolved
names, hence also with the support subset. The script accepts this
second exact digest for the disjointness check only. It retains the
original digest and the separate guarded report unchanged.
