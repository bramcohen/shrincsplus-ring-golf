# Mathlib consumers and packaging limits

Use main 7804c3cce72a880fb2c3c1c63c311fa1ca3e8264. Run scripts/NonceMathDirect2752.py from the repository with builds, external graph from NonceTimeExternal2752, fresh report path, Fresh.364.tsv and Trim.670.tsv in that order. Static analysis only. Report SHA256 6be138eda0a7fdb6be3c514cc34d953e1b3b32032ae7e9c03d273a9c585c64c6. This regenerates one TSV row per direct importer with all direct Mathlib modules, explicit owner#constant references, lexical hints including comments, proposed treatment, alternate path flag, exclusive count and total reach. The archive supplied matching source bytes and an ilean for all 128. Exact client bytes need not imply identical dependencies. Explicit references miss syntax, automation, instances and inferred arguments. Hints and advice require individual review.

## Ceiling

Follow flat files recursively from SecurityClose2752 and SecurityBands2752. Of 8990, 7283 reach at least one of 128 direct Mathlib importers. Drop all those edges simultaneously. Propagate 2 for a witnessed external path to Mathlib, 1 for unresolved and 0 for resolved without Mathlib, taking max at joins. The 7283 divide into 5978 still exposed, 176 unresolved and 1129 clear. The other 1707 divide into 36 exposed, 1195 unresolved and 476 clear. For instance Alias29Rv has 180 clients counting itself with no second local root, but ShrincsGolf imports Mathlib transitively via Parameters. The theoretical ceiling is 1305 local modules before merging, even with every use eliminated. Generated tables missing on main remain unknown.

There are 2228 explicit Mathlib references counted per module, with 121 nonempty rows. Retain the specialized library in 18 cases and separate finite algebra from data where practical in 79. Seven candidates use combinatorial functions and may admit a shared recurrence with a later bridge. Four use only explicit List references and merit local induction or Std checks. Two need a power-lemma audit. Ten retain other algebra pending inspection. Alias29Rv is already exposed. Of the seven empty rows four need further tactic review, and three are priced below. A simple import deletion is unsafe in all three.

## Ordinary import options

For a set K of files, move the root's direct Mathlib imports to **every** immediate client outside K of a file inside K. Every dependency path leaving K in the consumer direction crosses this boundary. Consequently all downstream consumers keep the named imports even when they previously had another route. This accounts for redundant headers conservatively. The script verifies the change in reach on main. The fixed schedule projections use older graphs, matching names and traversing actual bundle dependencies. These are sensitivities only.

* RankCertCore, KGroups, KCornerGen and KFastStep under Uniform2752FinalPProductRankCert. Move Mathlib.Tactic.Eval onto 39 clients. Literal eval% downstream prevents claiming the whole 112-module family. Four launches escape on main and the repeated headers cost 1026 bytes. In Fresh every exposed bundle already includes a boundary client in its closure. In Trim the four exceptions B601, B604, B605 and B607 each have 122 other direct importer names.
* Uniform2754RimArithmeticDefCore and Guard. Spell Nat and Int explicitly and restore the four imports at four clients. DefRank uses choose and DefSlot uses ring. Check List.sum and the guard calculation under core. Two launches escape for 468 header bytes.
* Fraction. In encode_lt use Nat.mul_add, Nat.mul_one and Nat.add_comm for the distributive identity. Check List.prod lemmas and replace notation. Restore imports at five clients for 812 header bytes and one launch. Both this and the preceding change have boundary clients in every affected bundle in both schedules.

None of these moves clears a bundled launch of Mathlib in either projection. No measured CPU or memory credit. The full-launch model in NonceMathQueue2752 gives extremely optimistic unmerged sensitivities of 37.6, 18.8 and 9.4 CPU seconds respectively. Avoid these edits for fixed bundles. Narrowing umbrella imports can still matter inside exposed bundles as in W22.I3.

## Submission checks

Use ordinary import headers only. Exclude any module-keyword, public/private header or prelude variant. No W22 option requires it. Apply the limits relayed by primary for contest rules at a0ba3289 to the **final** entry tree, including directories and helper files. If h extra entries exist then the bundle count must be at most 1000 − h. Every emitted file including headers must fit 8388608 bytes. Raw bundle projections from column five are separate from final submission size.

| Schedule | Entries before extras | Extras room | Largest B | Per-file room B | Projected total B | Excess over 33554432 B |
|---|---:|---:|---:|---:|---:|---:|
| Fresh | 364 | 636 | 288183 | 8100425 | 68868417 | 35313985 |
| Trim | 670 | 330 | 531771 | 7856837 | 67161003 | 33606571 |

No projected file exceeds the cap. Neither raw schedule clears the total cap. Recount after reduction and emission.

| ID | Option | Stage | Owner | Risk | Evidence | μG | ΔB | ΔCPU s bundled |
|---|---|---:|---|---|---|---:|---:|---:|
| W22.I6 | Sink Eval | 2 | astra-w22 | high | this note | 0 | +1026 | 0 |
| W22.I7 | Sink Rim imports | 2 | astra-w22 | high | this note | 0 | +468 | 0 |
| W22.I8 | Sink Fraction imports | 2 | astra-w22 | high | this note | 0 | +812 | 0 |
| W22.I9 | Count entries including directories ≤1000 | 2 | astra-w22 | mandatory | this note | 0 | 0 | 0 |
| W22.I10 | Every file ≤8388608 B | 2 | astra-w22 | mandatory | this note | 0 | 0 | 0 |
| W22.I11 | Total ≤33554432 B and ordinary imports | 2 | astra-w22 | mandatory | this note | 0 | 0 | 0 |

Byte deltas include header duplication only, before consolidation and body changes.
