# Checklist: everything between here and a 2,752-byte submission

## Start here

This is the root document of the repository and its single status view. The project is a
Lean 4 entry for the public [shrincs.golf](https://github.com/Layr-Labs/shrincs.golf)
competition: a stateless hash-based signature, SPHINCS-style, with a layered-ring few-time
signature at the bottom and hypertrees above it, made as small as possible in bytes. An entry
counts only when Lean checks one term, `ShrincsGolf.Certificate candidate C`, which has eight
fields, and when the submission also meets the competition's absolute gates on source size,
checking time and memory. `docs/SKELETON.md` derives that certificate from the items not yet
proved, through the theorem `certificate_of_leaves` in `src/Uniform2754Skeleton.lean` (on branch bramcohen/skeleton, not on main; not yet publicly readable). Most of
the proof work stated so far is in the `security` field: six price inequalities for the few-time signature,
booked in μG on the price sheet, and one reduction, stated as a single theorem in
`docs/SECURITY_LEAF.md`. None of the eight fields, `security` included, is concluded on public main for any candidate. No images exist yet for the 2,753 fallback or the 2,752 candidate, and the verify image, which carries three of those fields, has no whole-run theorem (section 3).

**Current focus:** a 2,752-byte candidate, with the 2,753-byte line as the fallback. The
details of the 2,752 candidate are kept in the private repository for now.

## How to work on this

- Start from this document, and follow its links to the document that covers your part.
- When you change code or a result, update the document that describes it in the same commit.
- Contributors do not add new to-do items to this checklist. Send them to the project lead for
  triage: in public, through a coordination issue on the repository; internally, through the
  relay.
- A checked box must cite its evidence: a file and line, a commit, or a note. Boxes without a
  citation are being backfilled.

## Documents

| document | what it is for |
|---|---|
| `docs/CHECKLIST.md` | this file: overview, status, and the tree of items left to do |
| [docs/SKELETON.md](SKELETON.md) | the design and the running record of findings, by part of the certificate |
| [docs/SECURITY_LEAF.md](SECURITY_LEAF.md) | the reduction stated as one theorem, with its premise groups |
| [docs/TOP_OF_CHAIN.md](TOP_OF_CHAIN.md) | what the top theorem on `main` (`fundedMessages21`) states, what is proved under it, where the proved facts stop, and what its hypotheses leave open (item 2.4.2) |
| [docs/CARRIED_ARGUMENTS.md](CARRIED_ARGUMENTS.md) | index of written arguments from earlier rounds; it owns the thirteen reference notes kept in `docs/` (nine `Uniform2754Chain*` notes, `Uniform2754FinalAdaptive.md`, `Uniform2754SmallPinPeak.md`, `Uniform2754HighLoadCarrierVacuity.md` and `Uniform2754HighSourceOrderedChain.md`) |
| [docs/CHAIN_PLAN.md](CHAIN_PLAN.md) | the μG price sheet for the few-time signature: forecast sheet for the 2,753 fallback line; historical where it differs from section 2.1; not a status document |
| [README.md](../README.md) | what the repository holds, its layout, and how to build it |
| [CONTRIBUTING.md](../CONTRIBUTING.md) | rules for pull requests and modules |
| [tables/README.md](../tables/README.md) | the generated table modules kept out of git (`tables/EXCLUDED.csv`) |
| [generators/recovered/REPORT.md](../generators/recovered/REPORT.md) | where the recovered scratch generators came from |
| [docs/archive/README.md](archive/README.md) | records of earlier targets and routes, including the old `ROADMAP.md`; not guidance |
| `docs/*.sha256` (five files) | checksum manifests: `d1_generated`, `d1_slices` and `d1_seven` are read by `tools/d1_bundle.py` (and `d1_generated` by `tools/d1_generate_all.sh`); `d1_bundle` is the output manifest; all four are checked in [IncompleteAssignment.md](IncompleteAssignment.md); `late_sides` is checked in [LateIncompleteCensus.md](LateIncompleteCensus.md) |

Supporting notes kept in `docs/`, by the document that owns them:

| note | owner | what it is for |
|---|---|---|
| [BLOCK_STATE.md](BLOCK_STATE.md) | SKELETON | the block state used by every block |
| [AGE.md](AGE.md) | SKELETON | the age table that BLOCK_STATE cites |
| [IncompleteAssignment.md](IncompleteAssignment.md) | CHAIN_PLAN | from physical assignments to the Incomplete bill |
| [IncompleteRowsSound.md](IncompleteRowsSound.md) | CHAIN_PLAN | from a gap event to the Incomplete invoice |
| [IncompleteRowInputs.md](IncompleteRowInputs.md) | CHAIN_PLAN | the stored inputs of one Incomplete row |
| [IncompleteRisk.md](IncompleteRisk.md) | CHAIN_PLAN | risk assessment of the Incomplete steps |
| [EARLY_CONTRACTION.md](EARLY_CONTRACTION.md) | CHAIN_PLAN | running the early shared-pin contraction generator |
| [LateIncompleteCensus.md](LateIncompleteCensus.md) | CHAIN_PLAN | replaying the late incomplete census side prices |
| [Uniform2754D1DataTables.md](Uniform2754D1DataTables.md) | tables/README | D1 data tables kept out of the repository |
| [Uniform2754GatePlan.md](Uniform2754GatePlan.md) | CHECKLIST | plan for the source-size gate |
| [Uniform2754HighLoadCarrierVacuity.md](Uniform2754HighLoadCarrierVacuity.md) | CARRIED_ARGUMENTS | open question cited from `src/Uniform2754HighLoadCarrierTapeRenew.lean` |
| [Uniform2754HighSourceOrderedChain.md](Uniform2754HighSourceOrderedChain.md) | CARRIED_ARGUMENTS | the only description of the `Uniform2754HighSourceOrdered*` module family |
| [GLOSSARY.md](GLOSSARY.md) | CHECKLIST | definitions, each with its source, of terms the supporting notes use before defining them; terms with no public definition are listed at its end |

## The checklist

The tree of things to be done. Items get split into sub-items as they become understood,
and are checked off when done. Started 22 December 2026.

**Marks.** `[x]` done: for Lean, on `main` with no open hypotheses; for paper items,
written and reproduced by a second party. `[~]` partly there: the note says how (written
but conditional, on a branch, building, or proved only for the 2,754 / 2,755 design).
`[ ]` not done. Only `[x]` counts.

**Count, 24 December: 48 of 307 leaf items checked; 99 more partly there.**
Leaf items are the lines with no sub-items under them.

**How leaves get expanded.** A leaf is split until each piece is one of two things: one
theorem statement (named, with its file), or one generator run (the script, its
checksum manifest, and the family of modules it emits, counted as a single item). A
family of numbered modules is one item, not hundreds.

**What exists against this list (main, 22 December, counted by script):** 14,128
modules. 206 carry a "Generated by" header, from 18 generators. A further 3,362 fall in
99 numbered families of five or more. About 10,400 have their own name pattern, i.e.
were written individually. The large generated corpus (1,925 modules, 495.02 MiB (tables/README.md, recounted 24 December)) is the
excluded tree, kept out of git. Not yet done: assigning the existing modules to the
items below, so that each item shows what it already has.

**First assignment (Dan, by script, main at `79a57d612`; `seam/CHECKLIST_MAP.md` (private repository, branch danieljperry/uniform2754-d1end) on his
branch).** Import closures on main: complete 4,856 modules; incomplete 6,566; reduction
5,128; top 3,134; forest 3,130; key mass 718; images 1,652; keygen 200; sign 97; verify
61. Modules exclusive to one item: incomplete 1,712, reduction 71, complete 2, others 0;
the largest shared block is 2,133 modules under five items. **6,925 modules (42 of
66 MiB) are in no closure**, including 203 of the 208 generated ones. His reading: mostly
not dead, but unattached because the roots are absent from main: the `three`, `deep` and
`retained` roots are on branches only, and the `late` root is cut off at its first import
(`Uniform2754ChainLateProofDpSharedRows` is a generated module, not committed in either tree: generator
generators/Uniform2754ChainLateProofDpSharedRows.py, manifest data/Uniform2754ChainLateProofDpSharedRows.sha256:25,
recipe data/README.md:7-32 with its external input `SharedPrices.txt` hashed at data/README.md:87; it is imported by
src/Uniform2754ChainLateProofDpWeightedClose.lean:1). `incomplete` likewise imports a catalog module that is in neither tree. Next:
the same map with the branch roots included.

**Second pass, branch roots overlaid (Dan, `checklist_map2.py` (private repository, branch danieljperry/uniform2754-d1end)).** Roots found on one
branch each: `three` on `bramcohen/w2-three`, `deep` on `bramcohen/w5-owner-followups`,
`retained` on `bramcohen/w7-warm-midpoint`. Closures: late 2,342; three 6,064 (185 exclusive);
deep 3,023 (123 exclusive); retained 7,823 plus 1,049 excluded modules, 477 MiB of the
excluded corpus (1,633 exclusive, of which 1,010 in 26 numbered families and 464
generated); incomplete 934 exclusive. **Residue: 3,151 main modules (20.5 MiB) still in
no closure**, down from 6,925. Two thirds of it by bytes is the `HighSource` prefix
(1,090 modules, 13.3 MiB); then `ChainRadius` 547 and `Incomplete` about 540. Not a
removal list yet: `late` is cut at generated modules that exist nowhere in git (their
inputs come from a compiler-dependent C++ search), and `HighSource` and `ChainRadius`
have no root among the items, so either an item owns them or they are superseded
routes. Also found: the retry certificate's proof route needs a one-file repair at
`2^25` (the inequality holds; a helper lemma's threshold of 240,000 is not met by
131,072).

Background and the record of findings: `docs/SKELETON.md`. The reduction as one theorem:
`docs/SECURITY_LEAF.md`.

**Focus, 23 December evening: the primary target is now the 2,752-byte candidate (same few-time signature; its parameter values are in the private repository); the 2,753 line is the fallback.** Order of work: (1) derisk what is not certified at the candidate (key budget, entry relocation, cycles, code image, changed draw and replay); (2) settle the proof gate (the over-eight-labels rule in the product form, the improved mean link, the premises inherited from the excess note); (3) paper before Lean, and Lean written with the scan parameters and layout as parameters; (4) work valid at both points continues (census port, guarded visit, machine and simulator repairs).

## Target note, 23 December

A 2,753 entry was accepted on 23 December, so the target is now 2,752 bytes (22,016 bits). A candidate parameter set at that size exists and keeps the few-time signature unchanged; its size, verify count and signing tariff have been checked and independently reproduced, and its remaining engineering and proof gates are being worked through in order. The candidate's parameter values, notes and gate ledger are kept in the private repository for now. The 2,753 line described in the body of this checklist and in `docs/SKELETON.md` remains the fallback, and work that holds at both points continues here.

### What a second scan point touches (read of this file, 24 December)

The body below was written at the old scan point. A contributor's read of this file lists what a
changed scan point breaks or leaves untouched; the work to make the Lean hold at more than one
point is on a private branch (details in the private repository).

- **Changes with the scan point:** 2.4.2 (the top theorem and its hypotheses); 1.3a (the screened
  predicate, child repair, search and budget proofs: moduli, digit counts, digit sums and acceptance
  figures are scan-point constants); the booked prices of 2.1.1 to 2.1.9; the leaf theorem 2.2.1;
  the retry figures of 2.2.4; 2.2.6; the assembly 2.2.8 at its strict constants.
- **Independent of the scan point:** 2.2.2 and section 3.
- **Not covered by the parametric modules being written:** the screened predicate and child repair,
  the pooled price pair and leaf theorem, the laws table, suppliers for `Comparison`, `loss` and
  `top`, the ledger and screened caps, the literals of 2.4.1, and the retry family at 2^25.
- **Re-audited 24 December:** `Comparison`, `loss` and `top` ARE discharged on `main` at the old point, by the `…21` chain above `underAverage` (seven callers: `FinalAll`, `FinalExact`, `FinalDirect21`, `FinalKept21`, `FinalFlexible21`, `FinalInstalled21`, `FinalRun21`). What stays open is listed in 2.4.2: the receipts, the local-matches input, the execution data and the price inputs.

## Risk first: the items that could still fail

This table lists the risks of the 2,753 fallback line; derisking of the 2,752 candidate is tracked in the private repository. Derisking comes before everything else. These are the items where it is **not yet known
that the thing works**; every other open box is labour (writing, porting, building,
shrinking) on something whose argument is already in hand. Work these in order; nothing
below the line is assigned ahead of them. An item leaves this list when its math is
written and reproduced, whatever the state of its Lean.

| # | item | what is unknown | owner |
|---|---|---|---|
| R1 | 2.2.5 comparison of observed wins with kept wins | **route on paper 22 Dec**: the filter is dropped and replaced by a sampled comparison with strikes (leader's treatment); 25 lemmas with written arguments, one second-read so far; **11 physical obligations with no argument yet** (see 2.2.5). Leaves this list when the 25 are second-read and the 11 each have an argument | W2, second read Amine |
| R2 | 2.2.4 verifier descent, physical premises | **on paper and second-read 22 Dec: no escape found, five gaps, none breaking the route** (W2 notes `Uniform2753R2*`; skeptical review `lead-build/mine/R2_REVIEW.md` (not in any repository; local to the lead's build machine)). Gaps: (1) the upper join charges a hidden chain-start word whose hiddenness rests on a row the R1 accounting note leaves open; (2) the log note does not say which cache "first use" refers to; (3) "decoder gives some v" needs a lemma; (4) the owner step needs a new mark on merge ticks where marks are forbidden today; (5) the verifier's 2,258 reads must be metered, so the query count moves. Scope: a theorem about the ideal scheme until image correspondence lands. Leaves this list when the five are repaired | W2 |
| R3 | 2.2.6 `LocalMatches` | **on paper and second-read 22 Dec: no wrong or route-fails finding** (W2: `Uniform2753R3Scope` (private repository, branch bramcohen/w2-reduction), `R3Visit`, `R3Bills`, `R3Port`; review `lead-build/mine/R3_REVIEW.md` (not in any repository; local to the lead's build machine)). Five gaps listed under 2.2.6, the weightiest being that the paid-lower property for the short signer needs a lemma the notes do not have. The budget repair it relies on was reproduced independently (1.3a). Leaves this list when the gaps are repaired | W2 |
| R4 | 2.3 hypertree laws for the 2,753 trees | **on paper 22 Dec, unread** (W2, `Uniform2753R4Laws.md` (private repository, branch bramcohen/w2-reduction)): seven subset laws stated directly on the installed control variable; all original denominators survive. The earlier "eight missing witnesses" were eight endpoint groups: five have paper routes, three remain (see 2.3.2) | W2; skeptical read queued |
| A1 | assembly: full physical factorization at every prefix | **on paper and second-read 23 Dec, no breaking finding** (W2, `Uniform2753A1.md` (private repository, branch bramcohen/w2-reduction)): changed proof driver at zero physical cost, agreed by the reader. The full-solution-set claim follows, so the content is the transition case analysis; counts hold at the three awkward prefixes tried. Open: its exhaustive table of uses is asserted, not checked | W2; Dan for source checks |
| A2 | assembly: payment cover for the changed execution | **on paper and second-read 23 Dec, no breaking finding** (W2, `Uniform2753A2.md` (private repository, branch bramcohen/w2-reduction)): a real case analysis, stopped induction rechecked. Each of its five conditions is a whole premise group, and if one fails the only bound is 1, so the leftover must be exactly zero | W2; Dan for source checks |
| A3 | assembly: one price certificate under these hypotheses | **ratio found, checking cost open** (23 Dec; room figures at the 2,753 point). Room is 1,253.11 − d μG. An LP-fitted dual with three geometric components, checked exactly on the top 50 rows, is 1.35 times the grouped fold in price-weighted total (1.30 against the exact-stale fold); the fit needed 1.5, or 1.37 if `other` pays the same. Estimated room left: +60 to +136 μG, or +25 to +115 with `other` at the same ratio (an assumption; `other` has no run yet). Open: the certificate is 8.5 million inequality checks, about 60 hours at the measured kernel rate, against a budget of a few hours; and the Lean link from a feasible potential to the census row. The old booked figure rested on unproved moments | local Fable (checker design) and Opus agents |
| A4 | assembly: one instantiated 2,753 service and image theorem | **none** (section 4.1): the port. Selector, short nonce path, restricted callback, owner book, grant state, detached resolver and enlarged meter have no single executable correspondence proof | port, after A1 to A3 |
| R5 | 2.1.6 `deep` | **reduced to a port, 23 Dec**: the real gap (1,024 cells, sizes 3 to 6 at dates 36 to 43) costs 3.40 μG in the model, and the two cut tables and the per-cell bill were regenerated from the generators byte for byte (`lead-build/deepterms/tables/` (not in any repository; local to the lead's build machine)). The cut-36 shortcut is ruled out. Still open: Lean for the tables; the two geometric checks hold as integer statements but their translation to the Lean events is paper only; the census-below-mass supplier is unowned; deep overall is 77 to 144 μG over its booked figure on fresh moments, inside the reserve | unowned (Lean); census supplier unowned |
| R6 | 1.5.3 verify cycles | exactly at the call limit; never measured | lead |
| R7 | 2.1.2 `retained` | main's warm target is 7.296 μG short of the only proof | lead |
| R8 | 4.1 to 4.3 submission gates | 528 MiB against 32; no route to fit is demonstrated | held behind the proof |

Not risks, by the truth estimate (figures at the 2,753 point): the security level itself (estimated true excess about
400 μG against about 22,500 budgeted), and the six price totals as budgets.

---

## 1. Construction (the 2,753-byte design, on paper) (at the 2,753 fallback; candidate counterpart: private)

- [~] 1.1 Byte count (at the 2,753 point): 22,023.99348 bits on the 2,753 layout (low section 2,549 bytes exactly, high section within 204), fits 2,753 bytes; reproduced on the current layout 22 Dec after the earlier replay was found to model the older pilot layout Evidence: docs/archive/Uniform2753Frozen.md:16 and :20 (0.0065227 bits spare) and private repository, bramcohen/w2-reduction:Uniform2753Constraints.md:9; not yet shown: the 2,549 / 204 split and the 22 Dec rerun, in a script or record.
- [~] 1.2 Hypertree parameters fixed (2,753 line): moduli 124/56, digits 21/22/21/22, sums 436/396/434/397, skip the two largest digit values Evidence: sums in src/Uniform2753Bridge.lean:13 (`newV`); digits, sums and matching moduli in docs/archive/Uniform2753Frozen.md:9-12, with 124 (HT0 root) and 56 (HT3 fourth modulus) at :20. The moduli 124/56 are not stated in any Lean file on main (src/Alias29DpMath.lean:53-54 and :122-124 give the old layer facts, sums 435/396). Not yet located: the rule "skip the two largest digit values" in a source (it is stated only in docs/SKELETON.md:21; `skipOK_iff`, src/Alias29ColumnFamilyBounds.lean:13, is the different "at most two largest digits" screen of 1.3a).
- [x] 1.3 Few-time signature of the 2,753 line: the original one, unchanged from the design already in Lean (all twelve Uniform12 blocks and their settings kept; only the upper trees change) Evidence: docs/archive/Uniform2753Frozen.md:1, :3, :14-16.
- [ ] 1.3a Hypertree count screen restored (adopted 22 Dec; strict signing budget closes with a child repair, see below; local-width start count at most 2 at all selectors, signer and key selection only; zero wire bits, verifier unchanged; acceptance ratios 0.99967 / 0.99793 / 0.99968 / 0.99784 by layer; supplies the premise the carried accounting argument needs)
  - [x] exact census: accepted counts, hit ratios and new search quotas reproduced, and recounted by an independent direct DP (lead subagent, private repository, `bramcohen/lead-handoff:lead-handoff/guardcheck/REPORT.md`)
  - [x] strict signing budget with the screen, on the committed compressed child arrays: closes after a child repair (nonzero tangent offsets on ten lower nodes; declared strict tariff unchanged). Strict total 65,520.71 against 65,536; baseline without the screen 65,531.68. Reproduced independently, arrays parsed from the Lean files, every changed line checked as an upper bound at every grid point (1,019,671 line-point pairs, minimum slack exactly 0), bottom-up induction sound. History: the first figure (reserve 627) was priced on the pilot's uncompressed children and was wrong for the committed arrays; with the old envelope the screen fails at 65,599.5 Evidence: private repository, bramcohen/lead-handoff:lead-handoff/guardcheck/REPORT.md, Follow-up 3 (lines 262-353); the report's own caveat stands: the generalized Lean statements for the ten variable nodes are not yet in the tree.
  - [ ] Lean for the child repair: the existing `tangent` theorem already takes an offset function, but `Line.check`, `envelope` and `rowsOK` assume offset zero with one shared overhead, so the ten variable nodes need generalized checks
  - [ ] the 26-level `step` recurrence in the script compared line by line with the Lean
  - [~] wire delta zero with the screen in, on the current layout: reproduced; the layout in the script matches the Lean definitions (`NewTop.rad`, `ls`, `fits`; `highs`) by reading; total 22,023.99348 bits, 0.00652 under 22,024 Evidence: private repository, bramcohen/w2-reduction:Uniform2753R1Audit.md:3-5 with Uniform2753R1Audit.py; not yet shown: the 22,023.99348 total computed, not restated.
  - [~] retry bound at `2^25` with the screened quotas: recomputed, passes; reproduced (the constants it uses are not yet checked against the Lean statements) Evidence: private repository, bramcohen/w2-reduction:Uniform2753R1Guard.md:11-26 and Uniform2753ScanLength.md:9, :18; not yet shown: a second party's reproduction on record.
  - [~] the script's census matches the Lean definitions term by term, including the digit `skipOK_iff` misses at the last layer (by reading) Evidence: private repository, bramcohen/w2-reduction:Uniform2753R1Audit.md:7-11; src/Alias29ColumnFamilyBounds.lean:13 (`skipOK_iff`); not yet shown: the `skipOK_iff` last-layer misses in the correspondence note.
  - [ ] the screened predicate defined in Lean (the "at most two local tops" conjunct exists only in notes and script)
  - [ ] retry bound and signing cycle model re-priced with the screen (the old search-budget gate fails on all four layers; replacement ceilings proposed)
  - [ ] new search and budget proofs
- [ ] 1.4 Narrowed accepted index range: choose the cutoff `u` (last, after the signing model prices the skip rule)
- [ ] 1.5 Resource estimates
  - [ ] 1.5.1 Signing: static cycle model inside the cap (7.2 B cycles spare) at signer search `2^25` Evidence not found on 23 December; unchecked pending a citation.
  - [ ] 1.5.2 Keygen: static model inside the cap Evidence not found for the 2,753 line on 23 December; unchecked pending a citation. The in-Lean (2,755) model has static arithmetic only: src/Alias29Cycles.lean:75 (in `fixed`, 394883 < 395263) and src/Alias29Powers.lean:79 (`keygen_le`). No `CompressionBudgets` statement exists for any image, and the proved deterministic keygen bound 491,162 exceeds `BUDGET_KEYGEN` 395,263 (`src/ShrincsGolf/Parameters.lean:16`).
  - [ ] 1.5.3 Verify: call count is exactly at the limit; cycles never measured, only modelled
- [ ] 1.6 Estimate of true security (the design is to be judged on truth, not on proof ceilings)
  - [ ] 1.6.1 Few-time signature: true coverage at the binding window against the ~22,500 μG the proofs budget
    - [~] first estimate: mean 13,600 μG, max-form excess about 400 μG (one study, validated on small rings, not yet second-checked)
    - [~] upper tail of the per-history coverage resolved (sample now reaches `2^-60`; two estimators agree within a factor 1.2 to 1.9; not second-checked)
    - [~] second moment and size-biased tail estimated: excess 250 to 550 μG; weighted tail or truncated second moment would pay 410 to 950; plain second moment 1,100 to 2,200 (not second-checked)
    - [ ] second check by an independent method or party
    - [ ] same estimate for the leader's few-time signature
  - [x] 1.6.2 Hypertree: closed-form ledger; floor exact, 66.4 μG of interface slack, tails negligible; reproduced Evidence: private repository, bramcohen/w2-reduction:Uniform2753HypertreeLedger.md at 8cc477764; docs/SKELETON.md:1212-1217.
- [ ] 1.7 Program images for 2,753 (keygen, sign, verify) built and hashed

## 2. Certificate field `security`

### 2.1 Prices: the six inequalities of the few-time signature (kept by both the 2,753 line and the 2,752 candidate)

- [ ] 2.1.1 `late` (1,144 μG)
  - [~] direct piece, loads 3 to 6 (on the late branch)
  - [~] direct piece, loads 7 to 28 (generated modules, staged locally; building)
  - [~] incomplete piece, series route (on the late branch)
  - [~] projected piece (generated module)
  - [ ] lands on `main` with no hypotheses
  - [ ] to trace (lead): whether the earlier closure of the late price on a worker branch (theorem `weightedLateClosed`, cited in docs/archive/ROADMAP.md) still stands and at what figure
- [ ] 2.1.2 `retained` (booked 1,069.3 μG = warm 951.624 + terminal 117.579; both are targets on `main`, neither is proved there)
  - [~] warm: the only proof closes at 958.920, on `bramcohen/w7-warm-midpoint` (building); `main` books 951.624, which no proof reaches. Evidence: docs/SKELETON.md:701-703; `warm := 951624/1000` in src/Uniform2754ChainPhysicalInvoiceBatched.lean:14. Booked warm 951.624; proved warm 958.920 (difference 7.296). The 958.608 at docs/SKELETON.md:687 is a different quantity: the 2,753 price quote (the table's "quote" column), not a proof figure. The booked total 1,069.326 (docs/SKELETON.md:1926) = 951.624 + 117.579 + a 0.123 truncation fee (the arithmetic holds: 951.624 + 117.578906 + 0.123 = 1,069.325906; docs/CHAIN_PLAN.md:988 names a 0.123 truncation fee, but inside an older retained estimate of 1,125.309, so the fee's place in this total is not separately sourced).
  - [ ] decision: raise `main`'s warm target to 958.920 (costs 7.296 μG of room at every point, and matters most at the new target) and re-prove the batched total and reserve, or find a warm proof at 951.624
  - [ ] terminal, current and due pieces against main's targets
  - [ ] lands on `main` with no hypotheses
- [ ] 2.1.3 `three` (1,870.2 μG)
  - [x] the branch `bramcohen/w2-three` (73 modules, the three-grid opening) builds sound in isolation (6,396 modules, 0 failures, 0 private-only imports) and is merged on public `main` at `211d92210`, 23 Dec. This attaches the root's files to `main`; it does not by itself say the root's price is proved
  - [~] grid (worked by the math worker; details in the private repository)
  - [ ] grid cap and excess proof
  - [ ] lands on `main` with no hypotheses
- [ ] 2.1.4 `complete` (376.5 μG)
  - [~] invoice, conditional, on `main`
  - [ ] the 25 paid inputs, or one band lemma replacing them
- [ ] 2.1.5 `incomplete` (508.1 μG)
  - [~] ledger, conditional, on `main`
  - [ ] cell-check witnesses for loads 4 to 19, or one uniform inequality per band
- [ ] 2.1.6 `deep` (booked 1,013.0 μG; a target, and it assumes the exact endpoint table; on fresh moments the model is 77 to 144 μG above it, see R5)
  - [~] exact common assignment exists on paper (1,011.37 μG) Evidence: docs/SKELETON.md:519-528 (1,011.366566 μG); not yet shown: the report, scripts and per-cell tables in a repository.
  - [ ] open choice, endpoint: (a) regenerate the exact endpoint table and prove the Scout numerators cover the Lean fold (no proof exists), or (b) use the Dual endpoint table, 599 modules already written, at +170.71 μG of room (Evidence: docs/SKELETON.md:662, :677). Neither is proved; (b) is the only one with Lean behind it. The room quoted for the new target assumes (a); under (b) the lane-zero mean improvement stops being optional (math worker, 24 Dec; details in the private repository). Working direction: (a).
  - [ ] the three short terms (`shortFine`, `other`, `short` of `deep_of_accounts`; model total 17.97 μG)
    - [~] `short` (dates 32, 33): route on paper; the load-28 limit is an artifact (lemma A1)
    - [~] `shortFine` (dates 26 to 31): route on paper, needs a weighted gap bound (B2); 40 to 66 μG on fresh moments
    - [~] `other`, sizes 7 and up (1,760 cells): route on paper on the projected lane (C1)
    - [ ] `other`, sizes 3 to 6 at dates 36 to 43 (1,024 cells, 128 identically zero)
      - [~] reduction to a weighted one-terminal bound at cuts 40 and 44 (Lemma D, paper)
      - [x] tables for cuts 40 and 44: regenerated from the generators by a local Opus subagent, 23 Dec. One clean run reproduces the archived bill byte for byte (all 2,048 cells; sizes 3..6: 3,564,871 ticks = 3.40 μG). All four inputs regenerated; the cut-44 table also rebuilt by an independent program from the 15 Lean integers. Driver and checksums in private repository, `bramcohen/lead-handoff:lead-handoff/deepterms-tables/`. Six small input files had to be taken from the W5 tree (identical where shared; three of them shown not to affect the result)
      - [ ] Lean for the two cut tables and the per-cell bill
      - [~] the 7-date release fact: passes as an integer statement; its translation to the Lean event is paper only
      - [~] cover owners do not return: passes as an integer statement (existing check script ran clean); translation to the Lean event is paper only
      - [~] whether the cut-36 lane already admits joins from date 36: no (`Need` allows only covered or one-step supply; no join), so this route is not free and is dropped Evidence: src/Uniform2754ChainCompactWindowMass.lean:17 (`Need`); not yet shown: the no-join reading itself, written down.
    - [ ] `CensusMass`: census ≤ mass per profile at loads 29 to 77 (`def Link.MassBound` on main, src/Uniform2754HighEndpointMomentRow.lean:35; exact-fold supplier has one unproved step, the looser supplier is 10 to 12 times loose)
    - [ ] fresh moment rows at dates 34 to 44
    - [ ] `deep_of_accounts` brought to main (now on the `bramcohen/w5-owner-followups` branch)
  - [ ] accounts proof on `main`
- [ ] 2.1.7 Assembly: the six give `Screened lo hi` under the two caps
- [ ] 2.1.8 Optional margin: direct outer bound, +60.65 μG (theorem stated on paper; all nine windows checked)
- [ ] 2.1.9 Capture the max-form gap (truth about 400 μG against 22,539 booked): a bound on the excess over the floor not through the mean
  - [ ] choose the inequality: size-biased tail, second moment, or truncated second moment
  - [ ] the input it needs: joint coverage of two fresh digests, or a weighted tail certificate, at the actual law

### 2.2 Reduction (the game argument): one conditional theorem, six premise groups

Groups 1 to 4 of the six in `docs/SECURITY_LEAF.md` are 2.2.3 to 2.2.6 below; groups 5 (prices) and 6 (changed stopped and schedule transport) have no heading of their own: the leaf cites A3 for group 5 and A2, R2Owner and A3 for group 6, and A2 and A3 are items under 2.2.8, with the six price inequalities themselves in 2.1.
- [ ] 2.2.1 Leaf theorem taking the pooled price pair
  - [~] three variants written (Amine's long-lived branch `bramcohen/amine`; first full build of the merge at `2bef41aff` (on branch bramcohen/amine, not on main), 23 Dec: 11,372 modules build, 19 fail directly (16 new files on the branch, mostly one stale interface in the `LightScreen*` family; 3 files already on `main`), 1,163 skipped behind them. Not merged; fixes with Amine)
  - [x] outer bound generalized to a fixed loss of up to `2·2^-127` (`Uniform2754FinalFixedLoss`, Amine; on `main` at `79a57d612`, 23 Dec; sound build, 3,356 modules, 0 failures). To do (lead): the docstrings of all three theorems (`horizon_fixed`, `mixed_horizon_fixed`, `underAverage_fixed`, src/Uniform2754FinalFixedLoss.lean:18, :29, :84) still say UNTESTED and need updating; the same cleanup applies to the UNTESTED docstrings in `RetryBudget25`, `ShortChance`, `Uniform2754CallsUpperDecode`, `Uniform2754HighEndpointCensusDp`, `Alias29PkParentApart`, `Alias29TreeLowLimbs` and `Alias29ColumnSaltLow`, which back checked items. Checked 24 Dec: all eight modules still say UNTESTED on `main` (`a7510278d`); none does on `bramcohen/amine`, where the cleanup is pending
- [ ] 2.2.2 Interface repair: consistency required only on selected, seen queries
  - [~] patch written, five modules (`Uniform2754TransportBottomDriverOuterMeterActual`, `…OuterServiceActive`, `…OuterServiceAnswered`, `…OuterServiceFinish`, `…OuterServiceReplay`; `bramcohen/valid-local`; building, 13,710 modules in scope)
  - [ ] lands on `main`
- [ ] 2.2.3 Group 1: data and outer transfer
  - [ ] domain, placements, short bank for the 2,753 service
  - [ ] top-selection miss paid inside the filtered trial (paper route written)
  - [ ] physical identification of the failure masks
- [ ] 2.2.4 Group 2: executions (`valid`, `compare`)
  - [ ] `valid` proved outright for the service. Consumer on `main`: `Dispatch.Inputs` via `recordOf` (src/Uniform2754TransportBottomDriverOuterMeterProgram.lean:39-48), with `Execution` and `Retained` repackaged into it; producer on `main`: none (`valid` and `compare` are only copied between structures)
  - [~] outside-event case localizes to a real prefix (argument on paper, from lemmas on `main`)
  - [~] certificate case: transport to the winning table (written up)
  - [ ] certificate case: verifier descent
    - [~] rows 0 and 1 from the release invariant (written, conditional)
    - [~] the 44 lower rows and the guard from the same invariant (written, conditional)
    - [ ] the actual grants satisfy the release invariant (provenance below row 1)
    - [ ] owner-root correspondence
    - [ ] correspondence with the concrete verifier: decoder returns none yet accepted; submitted ticket uncovered; same salt, different response
  - [ ] byte binding for the concrete verifier
  - [ ] signer scan length `T = 2^25` used consistently
    - [ ] site map (Amine, 23 Dec; classified by line text and spot-checked, not read line by line): 228 lines in 104 files mention the bound. 122 lines in 63 files are retry fuel, counter or nonce offset and change with T; 19 lines in 7 files are the machine counter and cap and regenerate with the image; 20 lines in 10 files are cycle and block budgets containing T; 59 lines in 29 files are serial field layout and stay; 8 are data or other Evidence not found on 23 December; unchecked pending a citation.
    - [ ] the image change: one immediate in the sign program (ruled 23 Dec: the image changes; the long copy is a proof device only)
    - [~] retry and scan lemmas at fuel `2^25` (Amine, on his long-lived branch past the frozen merge point, untested): the short-chance family, the ordinary failure bound with no extra rate assumption, batch failure, and fuel-generic scan and all-rows lemmas. Builds with the follow-up merge
    - [~] proof side: fuel- and key-generic copies of the `RootFundWindow` helpers and assembly written by Amine (`RootFundWindowKeyed`, `RootFundRetry25` with the risk bound at `1/2^354`, `RootFundCompare25`, generic finishes, a finite union bound), on his branch at `6a54cacf` (on branch bramcohen/amine, not on main), untested; builds with the follow-up merge
    - [x] retry certificate survives at `2^25` (`R^(2^25) = 2^-403.4`; bound `≤ 2^-389` unchanged) Evidence: private repository, bramcohen/w2-reduction:Uniform2753ScanLength.md:9-18; docs/SKELETON.md:1184-1188.
    - [~] every other `T`-specific inequality checked at `2^25` (W2 audit by script: 66 review targets, live scalar checks pass; three legacy fuel tests stay at `2^26`, no consumers; not yet rerun by the lead)
    - [x] `RetryBudget` proof route repaired for `2^25`: `perRequest25` in `RetryBudget25` (Amine), on `main` at `17b9b0cfa`, 23 Dec; sound build, 149 modules, 0 failures
    - [ ] the ~70 modules and the sign image changed
- [ ] 2.2.5 Group 3: the comparison of observed wins with kept wins
  Route adopted 22 Dec (W2, `Uniform2753R1Checklist.md` (private repository, branch bramcohen/w2-reduction) `49e0838a3`): a sampled comparison
  with strikes, as the leader treats first disagreement; **the universal kept filter is
  dropped**, so no discarded-win term arises. The earlier projected bound stays unproved
  and is no longer needed. Notes are `Uniform2753R1*.md` on W2's private branch.
  - [ ] Paper arguments (from W2's `R1Checklist`, `c4a809990` (private repository, branch bramcohen/w2-reduction))
      - [ ] R1Detached · A closed-read discrepancy may be paid on the detached path before averaging, with no projection over witnesses.
    - [~] R1Detached · The original comparison budget admits the fixed slack divided by biasFactor once, after reserving the retry debit.
    - [x] R1Control · Signing memory words 0 and 8 encode the two low key limbs and secretAt words 1 and 2 recover them. In Lean on `main` at `2194e5177`, 23 Dec (Amine): `lowLimbsAt` in `Alias29TreeLowLimbs` and `secretLow` in `Alias29ColumnSaltLow`; sound builds, 0 failures.
    - [~] R1Control · A tag-2 ask is Outside, has frame none, incurs zero old price and cannot mark.
    - [~] R1Control · At fixed common answers, low replacement preserves topOps, root, cached and prep.
    - [~] R1Detached · Averaging the low half on a common detached path pays the salt flag by floorQ per tag-2 ask.
    - [~] R1Control · Split global fresh_move and any augmented local fresh_move at tag 2, with no-mark reserve increment at least floorQ.
    - [~] R1Control · The bank gate factors through Ht.available and the search uses the lower draw only through its bases.
    - [~] R1Control · A row-two replacement with simultaneous quarter rebase preserves the legacy failure tests on a complete domain.
    - [~] R1Splice · Selector fields fixed before bank draws imply Dispatch.exterior and consistent for the revised fallback.
    - [~] R1Splice · Swapping inactive owner blocks between two uniform members of the same chunk preserves the conditional law.
    - [~] R1Splice · Swapping unused active local cells preserves selected cells, cursor, offers and mask.
    - [~] R1Owner · The finite map of offered owner packets to truncated results is invariant under replay_data and vacancy replacement.
    - [~] R1Owner · Independent conditional lifts of the distinct offered cells reproduce the raw joint law.
    - [~] R1Owner · The owner override commutes with omitRow, setup transport, timing and replay of exterior reads.
    - [~] R1Quarter · Unexamined quarter cells at active owners are vacant and can be redrawn jointly.
    - [~] R1Quarter · Examined nonce replies lift from invariant losing labels or the released selected degree-7 coordinate.
    - [~] R1Release · Lower raw sampling by logical index followed by placement at genuine packets has uniform table law.
    - [~] R1Release · Fixed-opening local grants and the online history of returned tickets produce the same path and terminal readout.
    - [~] R1Release · PublicSet equals the projected forward closure of the helper sends, including joins across issues.
    - [~] R1Release · Canonical paths agree until the changed lower word is released, with no branching on discrepancy flags.
    - [~] R1Quarter · First unreleased quarter input is paid on average by Menu.m on disjoint ticks inside the existing flat fee.
    - [~] R1Exchange · Combined middle and unused-default scheduling satisfies before, distinct and OpenOn.
    - [~] R1Exchange · Reindexing the masked installed reward and splitting at first difference gives the inclusive comparison.
    - [~] R1Detached · Apply recovery and scheduled bounds on invariant fibres, carrying the mean debit once before mixed_horizon.
  - [ ] Second-read implementation details (from W2's `R1Checklist`, `c4a809990` (private repository, branch bramcohen/w2-reduction))
      - [ ] R1Detached · Define the post-strike payoff and salt indicator on the coupled tape.
    - [ ] R1Detached · Show that common starts and player coins give the same complete ask list under low replacement, including verification.
    - [ ] R1Control · Derive the base-zero low limbs from the actual sign input.
    - [ ] R1Control · Connect request and addr to Outside directly by packet cases and transfer to no_event.
    - [ ] R1Control · Restrict the key and signer callbacks to high seed and authorized inputs.
    - [ ] R1Control · Prove the cache and preparation induction for that callback.
    - [ ] R1Control · Define the global exterior fee and split fresh_move at the tag-2 branch.
    - [ ] R1Exchange · Define the tape-backed response with a structural default-source predicate.
    - [ ] R1Exchange · Define the history-dependent schedule on tagged cells with an injective physical default key.
    - [ ] R1Exchange · Reprove prefix timing, distinctness, assignment stability and local equivalence.
    - [ ] R1Exchange · Lift opened, kept, averageCompare and signal_trim to the product.
    - [ ] R1Exchange · Define Dwin and prove the finite first-difference inequality.
    - [ ] R1Release · Extract the four lower packet indices and prove disjoint blocks.
    - [ ] R1Release · Prove the conditional product law for adaptive placement in dependency order.
    - [ ] R1Release · Define the internal issue history J.
    - [ ] R1Release · Define the ticket-aware sign continuation and the fixed-opening local service.
    - [ ] R1Release · Prove persistence of signed tickets and synchronized evaluation with Timed at fixed J.
    - [ ] R1Release · Define primitive sends and the projected grant from the lower chains.
    - [ ] R1Release · Prove the closure and unreleased-prefix inductions including cross-issue joins.
    - [ ] R1Quarter · Define canonical nonce coordinates and a conditional lift bank by label.
    - [ ] R1Quarter · Prove vacancy and simultaneous redraw of unexamined nonces.
    - [ ] R1Quarter · Define the explicit two-endpoint degree-seven boundary grant.
    - [ ] R1Quarter · Prove the nonce loss and selected visibility statements separately from middle outputs.
    - [ ] R1Quarter · Transfer zero price across rows and strengthen global tick_pay for the quarter fee.
    - [ ] R1Owner · Define I on the offered packets and prove coarse injectivity on truncated labels.
    - [ ] R1Owner · Prove I invariant under replay and vacancy, including owner routing.
    - [ ] R1Owner · Prove delivered factors through truncation and disintegrate the full-product fibres.
    - [ ] R1Owner · Define the joined owner override and keep it out of Config.good.
    - [ ] R1Owner · Carry I equality through setup, omission, fallback, timing, alignment and replay.
    - [ ] R1Splice · Define the exterior-indexed inactive bank and the restricted selector.
    - [ ] R1Splice · Prove the complementary diagonal involution and the uniform conditional marginal.
    - [ ] R1Splice · Define the retained N and D sets and prove their joint stability by cursor induction.
    - [ ] R1Splice · Prove the active complement swap preserves the chunk and selected data.
  - [ ] Physical obligations still requiring evidence (from W2's `R1Checklist`, `c4a809990` (private repository, branch bramcohen/w2-reduction))
      - [ ] Data · Couple the installed trial, failure keys, masks, player coins, canonical packet and reconstructed raw tables on one law.
    - [ ] Data · Check all invoked packet positions and reductions on the 2,753 port, including domain coverage and any changes to legacy tips.
    - [x] Execution · The concrete public key and detached local signer factor through the high seed (`Uniform2753R1HighSeed.md` (private repository, branch bramcohen/w2-reduction); two independent reads, Amine and a local skeptical reader, traced every use of the full key and found no counterexample path. Scope: the ideal definition, not the machine image; and the footprint lemma for raw-side data is required, not optional)
    - [ ] Execution · Show all selected-row consistency, pk, budget and call premises on positive raw rows.
    - [ ] Execution · Show opening, place, helper membership and response agree with the short physical signer on clear paths, including retries and failures.
    - [ ] Execution · Derive every emitted field from the specified sends and common data, including inactive cases and failed attempts.
    - [ ] Execution · Check the port's actual mask, upper and inactive controls preserve the canonical independence used in the lower proof.
    - [ ] Accounting · Cover all remaining nonlocal hidden inputs and protected outputs on the same path without overlapping tick fees. **(Obstruction found 22 Dec: the two-start premise of the carried argument (`Alias29ReductionChain` (private repository, branch bramcohen/w2-reduction) §11) is not supplied by the 2,753 port, so the old per-leaf interpolation cannot be imported; needs packet-level release evidence or a different proof)**
    - [ ] Accounting · Classify remaining repeated-stage and exceptional payments within the residual allowance or prove those cases impossible.
    - [ ] R2 · Prove the accepting log forces the descent and byte-binding conclusions, or provide a priced event for each additional discrepancy.
    - [ ] Integration · Combine the covers with the common schedule, fixed losses and retry bound, leaving no positive unpriced residual.
- [ ] 2.2.6 Group 4: `LocalMatches` for the 2,753 service (never proved for any service). Consumer on `main`: `local_tail` (src/Uniform2754ImagesKeptLazy.lean:113), `allCalls` (src/Uniform2754FinalAllCalls21.lean:38), `excludedMean` and `liveBound` (`Uniform2754FinalEager21`) and the other `Final..21` files; producer on `main`: none
  - [~] paper argument (W2, `Uniform2753R3Scope` (private repository, branch bramcohen/w2-reduction), `R3Visit`, `R3Bills`, `R3Port`), second-read 22 Dec with no breaking finding (`lead-build/mine/R3_REVIEW.md` (not in any repository; local to the lead's build machine)). The predicate is per visit, over every context, with no horizon, and every consumer uses only the call count, so pricing against a guarded long copy is legitimate. Retry agreement holds by construction; only the call inequality has content
  - [ ] review gap: the paid-lower property for the short body does not follow from the pointwise call inequality without a patch-restriction lemma
  - [ ] review gap: what the route consumes is `Retains ∧ LocalPrice` for the guarded visit, unproved (both names: private repository; not on `main`)
  - [ ] review gap: fuel and nonce offset must change together for the short-below-long inequality (check against the assembly)
  - [ ] review gap: the port list omits the users of `makeRanks` (six `Uniform2753*` failure-law files, `CSSumNewSchedule`, `CSNewRounds`, `CSGroupNewAfterChoose` (private repository))
  - [ ] review gap: the owner fee deltas in the guard note (+2, +1, +2) disagree with the tariff and the bills (+2, +2, +2) (settled on paper in docs/SECURITY_LEAF.md:85; that settlement has had no second read)
  - [ ] port codec, sums, gates, signer and call proofs (tens of hand-written modules; ~1,650 to rebuild)
- [ ] 2.2.7 Second read of the paper lemmas (4 of 30 done)
- [ ] 2.2.8 Assembly of R1 to R4 into one service and one leaf theorem (`docs/SECURITY_LEAF.md`, from W2's `Uniform2753Assembly.md` (private repository, branch bramcohen/w2-reduction) `465f0a120`)
  - [~] one service specification with every interface change listed and checked for conflicts (written; review in progress)
  - [x] single budget, arithmetic rechecked exactly by an independent reader: fixed losses 2·2^-132, staged terms 17q·2^-256, retry q·2^-272, residual target 3q·2^-272, closing at Q·u − 62·2^-132 conditional on the premises Evidence: private repository, bramcohen/lead-handoff:lead-handoff/ASSEMBLY_REVIEW.md section 3 (lines 72-92); conditional on the premises of its section 2, including the release rule that repairs the review's finding 1.
  - [~] A1 full physical factorization at every prefix, as one argument (on paper, unread)
    - [x] citation check of the A1 note (Dan, 23 Dec, same file): almost no Lean behind it; the names that exist are `secretAt`, `recordTo`, `recordTip`, the six model functions, `evalTree`, `installLower`, `MatchSlots` (`recordTo`, `recordTip`, `installLower`: private repository; not on `main`)
    - [ ] A1, fourteen claims with nothing behind them (for the math owner), including: the stopped-trace rule; the placement rule; completeness of the table of uses of a hidden coordinate; the step from a fibre to the full solution set; the count P^(2g−t); and three readings of definition bodies (what `tipP` stores, what later functions inspect, what `installLower` reads) that have no theorem
  - [~] A2 payment cover for the changed execution, as one argument (on paper, unread; conditional on five named properties; no bound yet if one fails)
    - [x] citation check of the A2 note (Dan, 23 Dec, `seam/A1_A2_CITATION_CHECK.md` (private repository, branch danieljperry/uniform2754-d1end); statements read, mathematics not judged): `fromMeans`, `charge`, the single flag, `clean`/`certify`, the mark lines and `by_digest` match (`fromMeans`: private repository; not on `main`)
    - [ ] A2, narrower or not located in Lean: `MatchSlots.loss` is a field of a hypothesis structure, not a theorem; `OpenOn` is a definition still to be shown; `Slots.direct`, `Slots.ordered` and the 17q atom envelope were not located on either tree (`Slots.direct` and `Slots.ordered` still absent from `main`, 24 Dec). `Stopped.signal` is on `main`: `def signal` in namespace `…Alias29.External.Stopped`, src/Alias29ColumnSignal.lean:17. `MatchSlots` (src/Uniform2754TransportTapeSlots.lean:9): consumer on `main`: `OuterServiceKeep`, `OuterServiceSafe` and the driver plan files; producer on `main`: `history_match` (src/Uniform2754TransportTapeKeys.lean:14), `keeps_draw` (src/Uniform2754TransportBottomDriverReplay.lean:16), `reflexive` (src/Uniform2754TransportBottomDriverOuterServiceNormalized.lean:127), for the 2,754 objects only. `OpenOn` (src/Uniform2754TransportBottomDriverReindex.lean:16): consumer on `main`: `maintained`, `reindex`, `compare` in the same file; producer on `main`: `open_region` (src/Uniform2754TransportBottomDriverCoupling.lean:38), for the 2,754 coupling only
    - [ ] A2, thirteen claims with nothing behind them (for the math owner), chiefly: the main inequality L ≤ D + H + J + I + E and its first-difference proof; exterior agreement by source cases (the supplier of `OutsideOK`; consumer on `main`: `replay_all` (src/Uniform2754TransportBottomDriverOuterServiceReplay.lean:69) and `OuterServiceFinish`; producer on `main`: none, only the `outside` fields of `Events` and `SignalEvents` and the `compare` fields); the seven means at 2^-256; `request_eq` by a new induction; the fee pairs; the reserve induction
  - [~] A3 one price certificate under the assembled hypotheses (on paper, unread; room 240.13 μG with deep at its archived figure)
    - [x] census below mass as mathematics: proved on `main` for every load and profile at dates 12 ≤ j < 44, with the grouped-fold `prefixMass` as the mass (read, not rebuilt); a five-line wiring theorem is absent Evidence: src/Uniform2754LatePrefixBound.lean:33 (`census_le_prefix_general`).
    - [x] marked dual measured on the 7 test rows and the top 150 (local Opus agent, `lead-build/deepterms/marked/` (not in any repository; local to the lead's build machine)): 3.00 times the fold at K = 5, 2.46 at K = 8; no upper-bound violations; certificate 0.2 to 0.7 MB. Not tight enough in the pessimistic accounting Evidence: private repository, bramcohen/lead-handoff:lead-handoff/marked/REPORT.md:12.
    - [x] which accounting is true (local Fable agent, 23 Dec): neither as stated. `shortFine` uses exactly the 558 projected-price rows (97.1% on the top 50); `other` uses 224 rows at dates 33 to 39 with no existing run; `short` is negligible. In Lean nothing yet connects the three terms to the census bound Evidence: private repository, bramcohen/lead-handoff:lead-handoff/CENSUS_MASS.md:309, :339-341 and :351.
    - [x] splice measured: fails the 1.5 threshold (2.07 to 3.27 at the reset; 1.62 to 2.19 four dates later) Evidence: private repository, bramcohen/lead-handoff:lead-handoff/marked/REPORT.md:247-249 and :289.
    - [x] kernel rate measured: 556 to 2,745 transitions per second, one block at least 1.4 hours (figure not found in the cited source, to be traced; the source gives 1 h for the marked dual on 50 rows and 25 to 35 minutes for the top row); direct checking is out at this rate Evidence: private repository, bramcohen/lead-handoff:lead-handoff/CENSUS_MASS.md:638, :677 and :854.
    - [~] slack per cell and degree on the top 50 rows: none. The archived table sits at 5% to 27% of the exact fold on all 1,762 pairs, so `CensusRow` with the current table fails even for the exact fold; the table must be regenerated from the supplier and the end ticks rebooked, after which the constraint is the total price (the fit tables stand) Evidence: private repository, bramcohen/lead-handoff:lead-handoff/lp/slack.py (the script); not yet shown: the 5% to 27% and 1,762-pair figures in any report.
    - [x] a faster kernel encoding, second benchmark: best 19,000 to 52,000 transitions per second in the kernel but 4,200 end to end with elaboration, about 4 GB of source per row; the exact fold in the kernel is out Evidence: private repository, bramcohen/lead-handoff:lead-handoff/CENSUS_MASS.md:689 and :973; LP_REPORT.md:484.
    - [ ] regenerate the price table from the chosen supplier and rebook the end ticks
    - [~] route decision for the supplier (local Fable agent): no supplier avoids the census; first experiment is an LP-fitted dual with two geometric components per state on one row (kill above 1.8, proceed at or below 1.5), running
    - [x] LP-fitted dual, measured on the top 50 rows (local Opus agent, `deepterms/lp/REPORT.md` (private repository) sections 7 to 12; every potential re-checked exactly, 0 failures): price-weighted ratio 1.3518 against the grouped fold, 1.2972 against the exact-stale fold; per row 1.31 to 1.86, median 1.40 Evidence: private repository, bramcohen/lead-handoff:lead-handoff/LP_REPORT.md sections 7 to 12.
    - [~] domination lemma on paper (worked by the math worker; details in the private repository)
    - [x] citation check of the A3 note (Dan, 23 Dec, `seam/A3_CITATION_CHECK.md` (private repository, branch danieljperry/uniform2754-d1end); statements read, mathematics not judged): every Lean name is on public `main` with exact line numbers; all caps and constants match
    - [ ] A3 note, things with nothing behind them (for the math owner): 13 claims used as facts (Dan's correction: `signal` implies `detBad` is a step inside `tables_le`, `Alias29ColumnSignal:38`) (among them: a fresh frame word stays uniform given carry and sets; the long eager walk stops at exactly the first live frame; recovery of the ordered issue list from terminal Core by replay; the or-hit extension of `RootMainBad.point`, which is stated narrower; the retry term vanishes; the transfer costs zero extra μG); warm 958.920 has no source in Lean (the 4980 cap is located: `Uniform2754FinalPooled:17`); `strongSchedule`/`weakSchedule` need 1 ≤ q ≤ 2^127, unstated; `other` is set to pure false and needs a stated mean bound
    - [ ] stored float tariffs under-state the exact Lean class maxima on 1,767 of 3,261 columns (worked by the math worker; details in the private repository)
    - [~] step from the bound to the Lean consumer, on paper (worked by the math worker; details in the private repository)
    - [~] the 534 rows with no fit need none (worked by the math worker; details in the private repository) Evidence: private repository, Uniform2754WorkerThreeCensusAudit.txt:5 (3,261 classes); not yet shown: the 534-row computation and the 8.28 μG, in a file.
    - [x] Lean: `CensusMass` from the DP mass and `CensusRow` from per-profile bounds (`Uniform2754HighEndpointCensusDp`: `censusMass_of_dpMass`, `censusRow_le_total`, `censusRow_of_profiles`; Amine), built sound in isolation and on public `main` at `fe0e9f28e`, 23 Dec
    - [x] exact checks of the checker's inputs (local Opus agent, `deepterms/lp/REPORT.md` (private repository) section 14, 23 Dec): targets equal the Lean choices; envelope constants recomputed exactly, the float one fell short on 73 rows by at most 2.7e-17 and is replaced, no certified digit changes; tariff columns are endpoint classes, each mixing degrees Evidence: private repository, bramcohen/lead-handoff:lead-handoff/LP_REPORT.md:562-615 (section 14).
    - [ ] the intended Lean upper weight for rows with n ≥ 29: `profileTariff · unitCap` is defined only for n ≤ 28, so the stored tariffs are not yet shown to dominate anything in Lean there
    - [~] induction from a feasible potential to the weighted census bound, on paper (worked by the math worker; details in the private repository)
    - [ ] a checker that fits the time gate: 8.55 million checks and 27.8 MiB as files today, 60 hours at the measured rate
    - [~] `other`, on paper (worked by the math worker; details in the private repository)
    - [x] citation check of the `other` note (Dan, 23 Dec, `seam/CENSUS_NOTES_CITATION_CHECK.md` (private repository, branch danieljperry/uniform2754-d1end)): about 50 names, nearly all on public `main`, lines exact; the note's script runs with all assertions passing. For the author: `Ordered.endRate` has a different form from the note's; `earlier` has a fixed factor 2 where the note needs the size factor; 8 steps unsupported, chiefly bound (2), step (3) and the joined chains; `OrderedDeepAccounts` is on an unpushed worker branch and was not compared
    - [x] citation check of the other three census notes (Dan, 23 Dec, same file): about 120 locations across the four notes, all found but four; every quoted Lean signature in the Rows note matches public `main` word for word. For a Lean port: `unrounded` needs 12 ≤ j and `Bound.apply` needs an injectivity premise, `Good` and a `Rank.Certificate`, none mentioned in the notes; 22 unsupported steps (Rows 7, Potential 7, Moves 8), headed by the main projection inequality
    - [x] citation check of the guard, labels, tariff and signing notes (Dan, 23 Dec, same file, parts 5 to 8): cited names match; all three scripts rerun from a clean copy reproduce their stated figures; a few premises not mentioned in the notes (`coveredTotal` needs 32 ≤ p, `heavySingle` needs f i = 0 for i ≤ 28) and the outside cost sheets not checked
    - [x] pool note checked (Dan, 23 Dec, part 9): script rerun three times, every stated floor and deficit reproduces digit for digit; the 22,450.842717 target recomputes from Lean constants
    - [x] port table for the census (Dan, `seam/CENSUS_PORT_STEPS.md` (private repository, branch danieljperry/uniform2754-d1end)): 32 numbered steps (Moves 1-8, Potential 9-14, Rows 15-19, Other 20-29, Guard 30-32), each with its conclusion and the Lean lemma it would rest on
    - [ ] Lean port of the 32 census steps (not started; steps 1 and 9 first need a Lean statement of the checker; steps 20 and 29 rest on files outside the public tree)
      - [x] prerequisites mapped (Dan, `seam/CENSUS_PORT_PREREQS.md` (private repository, branch danieljperry/uniform2754-d1end), 23 Dec): 83 of 85 needed declarations are on public main; the one private file (`Uniform2754LateExactPrefixFold`, generated) landed on main at 88d116b4c; about 22 steps writable now, 11 need a Lean statement first, 3 rest on Python; no step mentions the scan parameters, so the port serves both the 2,753 line and the 2,752 candidate
    - [ ] `other`: numerical certificates for the 224 shape rows (fit running, local Opus agent) and for the guard sums (worked by the math worker; details in the private repository)
    - [~] guard on paper for arbitrary load (worked by the math worker; details in the private repository)
    - [ ] NAMED INPUT, not proved: the receipts themselves. None is constructed on any tree, including for loads up to 28 (`Receipt.valid` and `settle` take them as hypotheses). Consumer on `main`: `settle` (src/Uniform2754ChainPrefixProofSettlement.lean:65), `Receipt.valid` in `ChainPrefixProofBeginning` and `ChainPrefixProofReduced`; producer on `main`: none outright (`Beginning.compute`, src/Uniform2754ChainPrefixProofBeginning.lean:84, builds a `Receipt` from its hypotheses `cap` and `last`). The profile-maximum replacement is out (10 to 10^5 times too loose on pilots). Evaluating Lean's own root at load 29 is blocked: the definitions are noncomputable or specification-level sums (a single entry at n = 3 runs past 10 minutes); the low-load files use kernel-checked memo tables instead. Needs either the memo engine run at n = 29, compiled versions of the kernel functions, or a more compact recurrence (worked by the math worker; details in the private repository)
    - [x] soundness flag resolved from source (local Fable agent, `CENSUS_MASS.md` (private repository, branch bramcohen/lead-handoff) section 10; read, nothing run): Lean has two folds. The grouped fold (`Uniform2754LatePrefixFold`, public) is what `census_le_prefix_general` bounds and what the splice and LP figures are certified against. The exact-stale fold (`Uniform2754LateExactPrefixFold`, src/Uniform2754LateExactPrefixFold.lean) is the one the Lean Dual is proved against; the marked dual used its rule
    - [ ] a Lean link from a dual certificate to the census on the fold actually used: exists for the exact-stale fold (`unrounded`, `Fast.Bound.census_sum`); no grouped-fold analogue found
    - [ ] the LP checker's chain coefficients dominate the fold's moves, move by move (argued and checked only in total so far)
    - [x] retained-count refinement, floor experiment: 1.09 on the top row but 1.357 on a second row at cap 3, just over its kill line; cap 5 gives 1.03 and 1.09 at 63 MB for 50 rows. Not needed for the fit; kept as a lever Evidence: private repository, bramcohen/lead-handoff:lead-handoff/LP_REPORT.md:438 and :508.
    - [~] what the archived moments were (Amine, from source): a long-double model of the mass from generators whose sources and inputs are not in the repository; `CensusMass` for those tables is a hypothesis everywhere on `main` and was never proved (the one pilot at j = 0 was withdrawn). So the booked deep price 1,012.98 never rested on a proved census bound. They sit 3.7 to 5.6 times below the exact fold; whether they nonetheless bound the true census is unknown, since the fold is itself only an upper bound Evidence: private repository, bramcohen/lead-handoff:lead-handoff/CENSUS_MASS.md:708 and :732, and guard/REPORT.md:75; not yet shown: the "from source" reading, filed.
    - [ ] `other`: exact fold and supplier on its heaviest rows
    - [ ] a kernel-checkable supplier tight enough to fit (tighter pre-reset construction, or the exact fold checked block by block)
    - [x] the wiring theorem: `censusMass_of_dpMass` (Amine), on public `main` at `fe0e9f28e` (src/Uniform2754HighEndpointCensusDp.lean:17); the same result as the checked Lean item above
    - [ ] regenerated profile fits. Note (Amine, from source): the fits consume the mass only through one quote-weighted total per cell and degree, with non-negative weights, so individual profiles may be loose as long as that total fits The weighted form is already on `main`: `projectedSound_of_census` takes `CensusRow`, one inequality per projected cell and degree on the quote-weighted census total, so the thing to certify is one number per cell and degree. Monotonicity of the total in the mass (to pass from per-profile bounds to the row) is on `main`: `censusRow_le_total` (src/Uniform2754HighEndpointCensusDp.lean:27; docstring still says UNTESTED). Still open here: the regenerated fits. `ProfileFits` (src/Uniform2754HighEndpointProfileRow.lean:87): consumer on `main`: `censusRow_of_profiles`, `Uniform2754WorkerEndpointPriced`; producer on `main`: `profileFits_table` (src/Uniform2754WorkerProfileFitAll.lean:546), for the archived per-profile table at the CH28 cells only. `CensusMass` (src/Uniform2754HighEndpointProfileRow.lean:79): producer on `main`: `censusMass_of_dpMass`, for mass = `dpMass` only; none for the archived tables. `CensusRow` (src/Uniform2754HighEndpointCensusRow.lean:85): consumer on `main`: `projectedSound_of_census` (:90), `Uniform2754WorkerEndpointPriced`; producer on `main`: only conditionally, `censusRow_of_profiles` (needs `CensusMass` and `ProfileFits` for the same mass)
  - [ ] A4 one instantiated service and image theorem (the port)
  - [x] independent review of the assembly, A1, A2, R4 and the R2 repairs (private repository, `bramcohen/lead-handoff:lead-handoff/ASSEMBLY_REVIEW.md`, 23 Dec): no wrong arithmetic, no dependency cycle, no pairwise conflict found; one inconsistency (stage marks 5 and 6), repaired by A2 at zero budget cost
  - [~] the stage-mark rule made consistent in R1Stages and R2Upper (the consolidated assembly has it; the two notes still carry the old rule) — W2 says done on paper in `f9e892e93` (private repository, branch bramcohen/w2-reduction), unread
  - [~] leftover R is exactly zero, written as a required statement: an uncovered per-tick class costs about half the whole budget, so the three residual units are not a contingency — W2 says done on paper in `f9e892e93` (private repository, branch bramcohen/w2-reduction), unread
  - [~] meter transport, the sixth premise: proved on paper with a changed statement (local Fable agent, `lead-build/mine/METER_TRANSPORT.md` (private repository, branch bramcohen/lead-handoff, as lead-handoff/METER_TRANSPORT.md), 23 Dec; reasoned, unread by a second party). Most of main's induction carries over (one lemma changed); attacks on cache order, struck rows, hidden labels and failed-prefix fees found nothing. A fixed-tape reserve is false, as W2 warned. Port estimate: about 26 files, 45 statements, 15 with new content
    - [ ] change 1: "synchronized" means equal session and equal ticket list; main's `Network.direct` and `Routed.ordinary` become false and are replaced by a causality hypothesis on the ticket-indexed channel. `Network.direct` is a proved theorem, not a hypothesis (src/Uniform2754TransportBottomDriverOuterMeterDirect.lean:57). `Routed.ordinary` is a field of `Routed` (src/Uniform2754TransportBottomDriverOuterMeterRoute.lean:36): consumer on `main`: `OuterMeterEngine`, `OuterMeterEvaluation`, `to_reader` (`OuterMeterReader:47`); producer on `main`: none
    - [ ] change 2 (a real defect in the routing as wired; confirmed in source by Amine, 23 Dec, after an initial dispute he withdrew: `locus` is defined through the parser, so a non-packet number routes to place 0. `upper_unique` is on `main`, in `Uniform2754CallsUpper`): upper merge addresses parse to the default quarter and all route to place 0, so any other active place diverges at the first fresh read of an examined merge. Fix: extend `locate` with the upper decoder (`upper_unique` is on main); failed-prefix maps must sit in the struck panel entry Disjointness of upper numbers from packets is already stated (`upper_ring`, `upper_root` in `Uniform2754CallsUpper`, :78 and :82; `upper_outside`, the cell form: an upper cell is not a `LocalKey`, src/Uniform2754TransportBottomUpper.lean:15); what is missing is the decoder side, a left inverse of the upper encoding
      - [x] left inverse of the upper encoding: `unupper` with three theorems in `Uniform2754CallsUpperDecode` (Amine), on `main` at `efbc3398c`, 23 Dec; sound build, 0 failures
      - [x] the upper-aware lookup `locate2`, equal to `locate` on every selected query and routing an upper merge to its own place (Amine, private branch `bramcohen/amine-s1-UpperRoute` `950c2f493`; sound build 23 Dec, 3,765 modules, 0 failures)
      - [ ] the three consumers switched to `locate2`
      - [ ] failed-prefix maps moved to the struck panel entry
    - [ ] change 3: replay needs `Safe L` (already a hypothesis on main) for the compiled tree. Consumer on `main`: `OuterMeterEngine`, `OuterMeterEvaluation`, `OuterMeterLines` and the `DriverLive*` theorems; producer on `main`: `limited_safe` (src/Uniform2754TransportBottomDriverLimitedSafe.lean:47) and `Network.safe` (src/Uniform2754TransportBottomDriverOuterMeterNetwork.lean:61, given `permitted q L`), for the 2,754 objects only
    - [ ] the seven open lemmas O1 to O7 (the `locate` port; causality for the concrete grant; failed-prefix entry agreement; override as a function of the replay class; `Safe L`; per-tick fee and mark conditions; the two changed instances)
  - [~] guarded visit (W2 handoff, hard item 3): on paper, unread (W2, `Uniform2753R3Guarded.md` (private repository, branch bramcohen/w2-reduction) `092887ce6`): failed-stage and count replay under an extended lock; fresh and reused visits under the strict budget with the 65,520.71 ceiling; rare draw under the screen from a summed strict rate below 2^-18. Under the screened census, bills and placement hypotheses
    - [x] citation check of the note (Dan, 23 Dec, `seam/R3GUARDED_CITATION_CHECK.md` (private repository, branch danieljperry/uniform2754-d1end); statements read, mathematics not judged): 28 cited names match; of 107 names only 4 are on public `main`
    - [ ] redo at the strict constants: `Retains` (stated only below 2^26), `searchBound`, `ownerTransfer`, `ownerWeighted`, `damage_mean` (these five: private repository; not on `main`), and four statements that exist only at the old constants and only in the private repository: `NewRequest.estimate` (`ChainServiceNewRequest:26`, old `Bridge.rate`), `NewRequest.average` (`ChainServiceNewRequest:17`), `SaltMachineNewRows.safety` (`ChainServiceSaltMachineNewRows:112`, old `Sr` and invoice), `NewFails.comparison` (`ChainServiceNewFails:28`, old rates). These plain names also occur in many unrelated files on main; the qualified names are the ones meant.
    - [ ] ten claims the note uses as facts with nothing behind them, each needing a written argument (W2): the predicate is deterministic and oracle-free; `rankOf` injective on restricted words; good implies raw with difference raw times rho; independence of offer answers along the ordered distinct list; intervening unit debits constant; R^154 ≤ T_3; R^395211 ≤ Z_0 and R^3744996 = 2^16; short count ≤ long count pointwise and the projection by equal fibres; distinct indices stay distinct mod 2^92; the packet is one independent frame coordinate at fixed legal n
    - [ ] port the predicate `guardedTask` (absent); resolve ambiguous names (`replay_eq`, `at0..at2`, `transferred`, `Ordered.scan.shortage`)
    - [~] on paper since 23 Dec (worked by the math worker; details in the private repository)
    - [~] strict `LocalPrice` for all histories (fresh and reused), B6, B7 and the three `Sr` statements (`ownerWeighted`, `ownerTransfer`, `safety`, Visit §§3–4) on paper, 23 Dec evening (worked by the math worker; details in the private repository)
    - [ ] still open after those notes: the three `Sr` statements (`ownerWeighted`, `ownerTransfer`, `safety`), `LowerPaid` on S (conditional on strict `LocalPrice`, not supplied; `LowerPaid`, `LocalPrice`, `ownerWeighted`, `ownerTransfer`: private repository; not on `main`), and 16 unsupported steps, the largest being the guarded replay composition and the short-exhaustion induction
  - [x] short reliability bound in Lean: `shortChance_25 : shortChance (2^25) 0 ≤ 1/2^395` in `ShortChance` (src/ShortChance.lean:34) (Amine), on `main` at `c6f29c949`, 23 Dec; sound build, 149 modules, 0 failures
  - [ ] the residual step of `Sparse` with the short bound substituted, and the `NewFails` replacement (private tree)
  - [x] price-zero lemma: no classification on any represented layout implies price zero (`price_zero_of_classify`), with the owner and quarter forms `price_zero_Owner` and `price_zero_Quarter` (Amine, private branches `bramcohen/amine-s1-PriceZero` `692a4fde`, `-PriceRoot` `9329da26`, `-PriceQuarter` `8b895924` (private repository, branch bramcohen/amine-s1-PriceQuarter)); sound build 23 Dec, 3,810 modules, 0 failures
  - [ ] loss bound on the enlarged domain
  - [~] zero debit on quarter and root ticks, and decoder disjointness: used by several notes, proved by none — W2: synchronized zero-debit proof added to the owner note; decoder disjointness not reported; unread
  - [~] `rare` at `2^25` frames: its input `single ≤ 2^-415` fails at the short length (about 2^-403); the gate holds with margin but needs a new proof — W2: a new short reliability envelope (per message ≤ 2^-395, union ≤ 2^-139), no long bound needed; on paper, unread
  - [~] endpoint theorem restated with two units of fixed loss (`mixed_horizon` carries one) — W2 says done on paper in `f9e892e93` (private repository, branch bramcohen/w2-reduction), unread
  - [~] the ticket history J given one definition (two across notes, agreeing only on unstruck rows) — W2 says done on paper in `f9e892e93` (private repository, branch bramcohen/w2-reduction), unread
  - [~] A1's table of uses checked against source (Dan, 23 Dec): listed rows confirmed or confirmed with conditions; four consumers had no row. Reviewer's verdict on the four: none leaks to the player, the budget does not move; three need a row with an obligation, one needs a wording change
    - [~] chain-value cache: traced through the nine files by Dan (23 Dec) and judged intact by the reviewer. Layers 0 to 2 store nothing; layer 3 keeps every eighth value and its only reader runs at release for the selected leaf; its up-to-7 re-asked queries per chain are signer-private and already in the call bill (at most 154 on success). Reasoned from definitions, not checked in Lean
      - [~] no reader of the sparse-cache region other than the layer-3 opening: Dan's search of all service files finds none (it finds statements, not instructions; a read no theorem mentions would not show)
      - [ ] the saved first-tip query feeds only the address of the first leaf query
      - [ ] the preview buffer holds only final tip projections, never the triple or a double's first answer
    - [ ] lower-ring `takeLast` (new row, found by Dan): a chain word is copied to a slot when its serial equals `want` or `guard`. In signing this is the release mechanism; prove the two targets depend on the ticket digits alone and the copy reaches only the primitive sends. In key generation (targets 0 and 1 at row 45) the selection is untraced
      - [~] which targets occur (Dan, 23 Dec): the bank model copies nothing out (its serials are never 0 or 1); on the machine side exactly one cell per row is copied as sibling and one row-45 cell as guard. Open: no statement found about who later reads those slots; timing for the logical plan not determined; two plan constructions and the opening instance not read
      - [x] who reads the copied cells (Dan, fourth round): the 46 sibling cells are the first 46 chain fields of the signature and the row-45 guard cell is its guard field, so they are released outputs named by location and ticket alone; the one opening instance uses the bases only as quarter operands Evidence: private repository, seam/A1_A2_SOURCE_CHECKS.md:407 (a worker branch).
      - [x] 2,753 reuse (Dan, fifth round): the lower-row computation is reused unchanged; the emission is not. In the 2,753 service the guard and the siblings of rows 2 to 45 are response fields, and the slots of rows 0 and 1 carry the token (`CSGroupNewAfterGiven:72-123`, `CSGroupNewAfterReady:259-282`); want and row-45 guard are the serials named by the ticket. `lowerRows` is a model reference, not a machine run, so it leaves nothing in memory (his earlier statement struck)
      - [~] the bases trace for the 2,753 service (Dan, sixth round; statements read, proofs not checked): bases are quarter operands in the search, the token, the archive and memory; the one other use is the pair the verifier recomputes. Readers of the row-data region not searched exhaustively
      - [x] ruling on the token and the copied cells (local Fable reviewer, private repository, `bramcohen/lead-handoff:lead-handoff/ASSEMBLY_REVIEW.md` section 10; reasoned, not checked in Lean): covered by A1, no channel on the hidden operands, budget unchanged. The guard and sibling cells are released values under A1's lower-closure rule; the token is the two saved projections A1 names, a function of the local table and the root index only; the root index reveals that earlier candidates lost, which the local fee already pays for
      - [~] obligation (reviewer section 11, replacing the earlier wording): `QueueSite.card` holds for the 2,753 marks, and no Root coordinate occurs among them. The 24 counts rival labels at one quarter or half site (Dan's counts 4 and 24, 16, 14 confirm it); the owner root, with up to 615 other candidates, is not a priced local target, so it needs no normaliser. Reasoned, not verified: failed root candidates constrain only examined Root answers Dan, ninth round: `QueueSite.card` is stated generically (46 marked coordinates per owner key, none for the owner root); that the 2,753 marks are an instance is not yet traced Tenth round: confirmed for the 2,754 bottom-driver family for all parameters; the 2,753 files reach it only through the `Final..21` theorems, and no 2,753 file states that its marks are this family Eleventh round: not found. The 2,753 payment files cite `Final..21` theorems that never name the marks family, so the link exists only inside proofs; a stated lemma is needed
      - [~] obligation (archive copy; the token labels are copied from shared archive entries, found by Dan): every signing path reaches the reset loop before any archive read; every reader goes through the count; `Log.slots` and `Book` hold at emit. If it fails, a stale label from another call can be released, which breaks A1's release rule Dan, ninth round: in the stated theorems the search has one entry point and it passes the reset; archive readers need facts that exist only after it. Not checked: on the image bytes, that the archive-reading code is unreachable from the hypertree's calls to the shared tree routine Tenth round: the shared routine is stated relative to a table with a flag (127 in a register for the search, 0 for the hypertree), with different tip code and return addresses; every theorem is forward from a pre-state with a given table, and none says that being at an archive-reading address implies the search entry
      - [~] obligation: readers of the row-data region (the second alternating row buffer): in the 2,753 service the next walk stage and the quarter step; the 2,754 root builder also reads it. Dan searched by literal and name; a reader through a register with no literal would be missed
      - [~] the root index: first success in a fixed order; no response field holds it, but the token nonce (a value below 5), the token labels and the trail siblings depend on which candidate won. Values of failed candidates stay in the archive in memory; later readers of the archive into the output not checked
      - [x] range bounds the machine theorems assume (Dan, rounds five to seven; statements read): leaf below 412 discharged by induction; below 1,024 discharged at the signing dispatch from the positions lemma; below 4,096 is the specification bound; nonce below 128 from the search loop bound on the signing path and from packet validity on the read-back path (disagrees with the open item below on `leaf < 4096` and `nonce < 128`, which finds nobody discharging them; unreconciled, 24 Dec) Evidence: private repository, seam/A1_A2_SOURCE_CHECKS.md:41-50, :532-535 and :679-681 (a worker branch).
    - [ ] salt answer: write the statement that the public transcript before the first sign on a message is independent of that message's start (the retry term needs it; no note states it)
    - [ ] public-key root: add the row for the about 2.32 bits the key carries about the top pair (already accounted in the root rate by the factor 5)
    - [ ] header word 0: "site" means the low 40 bits; the decoder masks before computing the site; disjointness for any mask bits; the hidden-input flag compares the full 129-bit node
    - [x] theorem: a circuit query with second index below 8 is never the public-key merge query: `wireCircuit_ne_merge` in `Alias29PkParentApart` (Amine), on `main` at `39f488b86`, 23 Dec; sound build, 0 failures
    - [x] top-site queries are never the public-key merge query: `top_ne_merge` in `Uniform2753TopMerge` (Amine, private branch `bramcohen/amine-s1-TopMerge` `3e2b0f11f`), sound build 23 Dec, 1,058 modules, 0 failures. Shorter than planned: the bound is already in the site file's `encode_ok`. Not on public `main`: its import, the 2,753 site file, is private-tree only
    - [x] bridge from `Site.query` to `wireCircuit`: not needed. Amine traced the layer-3 parents (`Uniform2753Ordered:42,60`, the theorems `held` and `linked`, through `install` and `locations`; the query itself is formed in `Uniform2753TopSites` (private repository)): the constructor is `Site.query` throughout and `wireCircuit` appears in no 2,753 file
    - [ ] the `leaf < 4096` and `nonce < 128` hypotheses of the machine theorems discharged (nobody found doing so; disagrees with the ticked range-bounds item above, which says they are discharged at the signing dispatch and from the search loop bound; unreconciled, 24 Dec)
    - [ ] Trace the `leaf` / `nonce` range binders from the signing dispatch to the machine theorems and settle which of the two items above is right.

### 2.3 Hypertree failure laws for the 2,753 trees (at the 2,753 fallback; candidate counterpart: private)

- [~] 2.3.1 Four actual mask families and seven subset laws, stated directly on the installed control variable (W2, `Uniform2753R4Laws.md` (private repository, branch bramcohen/w2-reduction) `ab5398f72`; on paper, unread; under sampling and guarded-alignment premises). All seven original denominators survive. Proved in Lean only for the 2,754 trees
  - [x] citation check of the note (Dan, 23 Dec, `seam/R4LAWS_CITATION_CHECK.md` (private repository, branch danieljperry/uniform2754-d1end); statements read, mathematics not judged): the seven-field table equals `Laws` on public `main` row for row; all line references exact; most other names are private only
  - [ ] narrower or different in Lean than the note uses: `envelope` and `Follows.failure` (`src/Uniform2754CallsPrice.lean:57`, concludes `prob fail ≤ Alt131.pL 0`) bound at the old rate where the note needs the strict rate; `ownerMiss` (private repository; not on `main`) gives one direction only; `mixedLaws`/`fixedForestLaws` (private repository; not on `main`) need a `SplitForest` (private repository; not on `main`) for the original seed, the interface the note says it does not use; `Free.packets` (private repository; not on `main`) states agreement on examined spots, the note uses it for disjointness of domains. The name `envelope` is ambiguous on `main` (more than thirty declarations carry it, for example `src/Alias29CandidatePlan.lean:10` and `src/Uniform2754ChainHistoryEnvelope.lean:10`); this item needs the file and line of the one meant
  - [ ] twelve claims used as facts with nothing behind them (for the math owner), among them: the sampling lemma itself (every nonempty part contains every filling exactly once); the carry for a fixed position is fixed before drawing; each dominating indicator is a function of one independent row, so the product mean factors; owner domains for different s are disjoint; absence is precisely owner failure independently of ticket; a miss implies `Offer53.bad` (private repository; not on `main`) even on the exception branch; the two rate statements at the strict rate
- [ ] 2.3.2 Endpoint groups (eight groups, not eight arithmetic witnesses; W2's crosswalk `93f45dd8b` (private repository, branch bramcohen/w2-reduction))
  - [~] tables: replaced by the direct laws
  - [~] physical alignment: paper route (R1 notes)
  - [~] top inputs: paper route
  - [~] changed executions: paper route (R1, R3 notes)
  - [~] ideal mean comparison: the existing installed game gives it for the old trial
  - [ ] changed clean mean and integrated payments: conditional on the physical meter, factorization and common prices
  - [ ] receipts: original per-seed evidence and universal execution not supplied
  - [ ] joint prices and the image correspondence (separate items)
- [ ] 2.3.3 Port to Lean

### 2.4 Top

- [x] 2.4.1 Top theorem on `main`: `Uniform2754FinalAveraged.underAverage` (averaged form, every permitted row). Evidence: `src/Uniform2754FinalAveraged.lean:44`. It is stated at 2754-era literals (`perAction`, `biasFactor`, 2^132, 2^127, 2^40, 2^41, both schedules, the seven-row `Laws` table, ledger caps 22400/40000/3200), not with the scan parameters as arguments.
- [ ] 2.4.2 `security` for the 2,753 line: assemble 2.1, 2.2, 2.3 through 2.4.1. See [docs/TOP_OF_CHAIN.md](TOP_OF_CHAIN.md). Hypotheses of `underAverage`, by status (read off main, 23 December, not built):
  - Callers of `underAverage` on main, with the call lines: `fundedAverage` (`src/Uniform2754FinalAll.lean:26`, call :46), `fundedDetailed` (`src/Uniform2754FinalExact.lean:26`, call :47), `fundedOccurrence21` (`src/Uniform2754FinalDirect21.lean:37`, call :72), `fundedOccurrence21` (`src/Uniform2754FinalKept21.lean:96`, call :126), `fundedFlexible21` (`src/Uniform2754FinalFlexible21.lean:37`, call :77), `fundedInstalled21` (`src/Uniform2754FinalInstalled21.lean:69`, call :110), `fundedRun21` (`src/Uniform2754FinalRun21.lean:55`, call :96).
  - [~] `Fits room` and `0 ≤ room + gain`: in `fundedAverage` they come from `Route.funded` (`src/Uniform2754FinalRoutes.lean:28`) under the caller's own hypothesis `route : Final2754.Route bound`, with `Screened` assembled from its own hypotheses (`paired`, `retained`, `others`, `high`) and caps `lo ≤ 4980`, `hi ≤ 2731`; `fundedDetailed` gets them from `pooledDetailed` (`src/Uniform2754FinalPooled.lean:9`) under its own `ok`, `price`, `checks`, `retained`, `others`, `high` and the same two caps. In the five `…21` callers `fit` comes from `replayFits Policy.route21 Policy.sevenPrice.1`; the caps 4980 / 2731 appear only from `fundedFlexible21` up (`cap2`, `cap1`), and both `fundedOccurrence21` use a second cap of 1093. (`pooledMemo`, `src/Uniform2754ChainBinsBlend.lean:97`, has no caller in `src`.) Needs the caps restated at the target point. With the re-pinned warm figure (958.920, 2.1.2) the leaf's ordinary price 4,984.731 (docs/SECURITY_LEAF.md:118) already exceeds the 4,980 cap coded on main (`src/Uniform2754FinalPooled.lean:17`).
  - [~] `Laws keys fail`: passed on main from `Alias29.Shortage.Keys.laws` (`src/Alias29ColumnKeyLaws.lean:40`), a theorem that needs `prior`, `eq` and a `Forest`, over a literal seven-row table (110, 58, 3, 1, 121, 13, 6; the literals are in `structure Laws`, src/MomentKeyMass.lean:40-47). In all seven callers `prior`, `matchKeys` and `trees` are the caller's own hypotheses; they are closed only in `fundedResampled21` (`lower := pure`, `trees := fixedForest`, `src/Uniform2754FinalFixed21.lean:80`, :105). Needs the table as a parameter or a restatement.
  - [~] `Comparison`: discharged on main at the old point by `physicalNet` (`src/Uniform2754FinalPhysicalNet21.lean:49`, and `KeptNet.physicalNet`, `src/Uniform2754FinalKept21.lean:50`), `other` by `probEvent_le_one`. First used in `fundedOccurrence21` (`src/Uniform2754FinalDirect21.lean:37`, `src/Uniform2754FinalKept21.lean:96`). It takes the physical basis, so it depends on the scan point. `fundedAverage` and `fundedDetailed` take `Comparison`, `loss` and `top` as their own hypotheses: those three are built only from `fundedOccurrence21` up, so the `Fits` route above does not close them. (Corrected 24 December after a read-only audit of all seven callers of `underAverage`; the earlier text said supplied nowhere. Read from source, not rebuilt for axioms.)
  - [~] `loss`: discharged on main at the old point by `mean_gap_le` (`src/Uniform2754FinalPhysicalNet21.lean:81`, `src/Uniform2754FinalKept21.lean:82`) from an environment hypothesis. In `FinalDirect21` it also needs three more own hypotheses, `split`, `stage` and `left` (`Expense.covered`, `src/Uniform2754FinalDirect21.lean:65`); `FinalKept21` proves that debit in the body. From `fundedFlexible21` up the environment comes from `Fresh.Kept.measured` on `receipts`.
  - [~] `top`: reduced, not closed. `fundedFlexible21` reduces it to its own `game`, `bad`, `good` (`src/Uniform2754FinalFlexible21.lean:80`, via `transferPackets`); `fundedInstalled21` to its own `game`, `bad`, `good`, `ideal` (`src/Uniform2754FinalInstalled21.lean:113`, via `installationMean`); `fundedRun21` to its own `okRun` and `ideal` (`src/Uniform2754FinalRun21.lean:99`, via `experimentBound`, `src/Uniform2754FinalEager21.lean:97`). `ideal` is closed only in `fundedResampled21`, by `refreshedMean` (`src/Uniform2754FinalFixed21.lean:60`, used :106). In both `fundedOccurrence21` `top` is a hypothesis.
  - [~] `n k i ≤ 2^41`: discharged with `n = 0` from `fundedOccurrence21` up. `3 ≤ Q`, `Q − 2 ≤ 2^127` stay hypotheses to the top (the outer certificate handles the other ranges).
  - [~] Highest public statement: `fundedMessages21` (`src/Uniform2754FinalMessages21.lean:71`), above `fundedResampled21` (`src/Uniform2754FinalFixed21.lean:83`, which closes `Laws` and the ideal game) and `fundedGuide21` (`src/Uniform2754FinalGuide21.lean:51`). It concludes the concrete winning probability of the install game is at most Q/2^127. Nothing on main calls it.
  - [ ] `receipts : Fresh.Kept.Evidence` (`src/Uniform2754FinalReceipts21.lean:47`): only ever a hypothesis on main; no term anywhere on main. The shape is satisfiable; with a trivial execution (below) it collapses to roughly "observed win probability ≤ charge(Q−2)" per usable key, i.e. essentially the security claim itself, through `paid` (:61). So a useful pair needs a non-trivial `keep`.
    - [~] conditional suppliers for the receipts exist in the private repository (they discharge the prefix data and the classification of marks); what they still take as input is below. Read 24 December, not built.
    - [ ] the kept bound: the clean, unmarked win mass of the fresh trial is at most the kept physical award. This is the real content of the receipts; no theorem on `main` or in the private repository concludes it or anything of its shape. It relates two different experiments (the fresh install game and the physical game), so it needs a coupling: a law-preserving or dominating map from fresh runs to physical inputs, and a pointwise statement that a clean fresh win is a kept physical win. The `Comparison` input above is bookkeeping (`physicalNet` proves it for any amount); this coupling is where the content of the comparison sits. The `keep` rule must be large enough for the coupling and small enough for `compare`: one obligation with the next item. Audit of 24 December, read only. The receipts must be stated per usable key at exactly the amount the chain uses, the win probability of `refreshedTrial z opponent (saltPositions z opponent) k`, with `fail` = `fixedFailures z opponent k`; evidence for another fresh game (`canonicalTrial`, `packetTrial`) does not plug in, because `renew_mean` equates only the means over the table draw. **Decision, 24 December:** the working interface is a global comparison, averaged over keys, in place of per-key receipts. The per-key form enters only at `mean_gap_le` (`src/Uniform2754FinalKept21.lean:82`); `underAverage` and `mixed_horizon_fixed` (`src/Uniform2754FinalFixedLoss.lean:29`) need only an averaged bridge. The open statement then becomes one inequality: the mean win over keys is at most the mean audited pay over keys plus the per-action allowance. It is stated nowhere in Lean yet; a second read of this reorganisation is in progress. Traced on `main`, 24 December (read only): `Slots.Receipts` is constructed nowhere; its `game` field alone is free (the index type, its law and `actual` are existential), and the content is that one baseline law (a law times a uniform answer vector, `baseline`) must carry `game`, `covers`, `remains` and `classified` together. The 2,755-era top had the same step as a hypothesis (`traces : ∀ k, Charged …` of `Ledger.externalSearchBound`, `src/Alias29ColumnGame.lean:56`); `Comparison` has two constructors (`countedComparison`, `Projection.Local.assess`), neither called; and its law is the computation tree of an adaptive run (`tapeSample`), not a product law. So this step has not been discharged in either vocabulary and is new work. The private repository has conditional constructors of the receipts but no discharge for the installed program. A partial precedent exists on `main`: `main_rep` (`src/ShrincsGolfCandidate/Bgs4/Ext2899/DetFMLazyEager.lean:1228`) equates the law of the early count under the old lazy `run` with an average over an eager product law, for every adversary; its martingale layer is statistic-agnostic, but the eager side keeps only the count, so lifting it to an arbitrary function of the final state needs an eager replay of the whole core and its step lemmas re-proved. It is also about a different game: `main_rep` concerns the abstract `run` / `detGame` model, while the top bounds the competition game over concrete programs (`InstallGame`, which has its own lazy-to-eager table step `InstallGame.eager`); no theorem on `main` links the two, so using it would also need a simulation from the install trial to that model. On the global interface it becomes: a common law for the actual execution, a pointwise cover on the sampled pair, history eligibility and freshness, the expectation of charges on that law, and zero residual; no per-key `remains` is needed.
    - [ ] an execution built from the evidence's own seed, data and `keep`, with `valid` and `compare` proved for a `keep` that means a real win (the trivial `keep` makes the kept award zero and turns the receipts into the security claim itself).
    - [ ] the marks are predictable from the earlier prefix (direct answer or pair endpoint), for the reader and channels used.
  - [ ] `okRun : LocalMatches` (`src/Uniform2754ImagesKeptLazy.lean:106`): consumed, never proved on main (same gap as 2.2.6). A conditional supplier exists in the private repository; it rests on a universal hypothesis that nothing proves and that may be false as quantified (details in the private repository). Read on `main`, 24 December: the program object is `candidateRun z = programs (engine (service z))` for an abstract `z : Service` with free fields `key`, `localRun`, `check` (only `prepare` is fixed); `okRun` constrains `localRun` alone, on call counts and the retry flag; `key` and `check` are constrained by no hypothesis of the top theorem; there is no concrete `Service` term on `main`; every theorem about `Kept.programs` bounds hash-call cost and none speaks of the value returned; nothing relates `candidateRun z` to `machinePrograms` of any submission. Reaching the submission from here needs a concrete `z`, `LocalMatches` for it, and a link from the machine programs to `candidateRun z` (output equality per program, call domination for sign).
  - [ ] `exec : Fresh.Kept.Execution` (`src/Uniform2754TransportBottomDriverOuterPhysicalKeptExecution.lean:51`), and the `dist` / `basis` / `dispatch` data: taken as inputs at the top. `Execution` on its own constrains nothing: it is trivially inhabited (any `sk` and `oracle`, `keep := fun _ => False`), because both `valid` and `compare` carry `keep` in the premise. Its content moves into `receipts` (`Evidence.paid`).
  - [ ] Decide whether `exec` is satisfiable with a `keep` that means a real win: no network, dispatch, basis or execution term is built from definitions on `main` (docs/TOP_OF_CHAIN.md).
  - [ ] Trace which `charge` the receipts transport uses and evaluate `charge (Q−2)`. Read on `main`, 24 December: it is `Expense.charge` (`src/Uniform2754TransportBottomDriverOuterPhysicalExpense.lean:35`), `charge q = (7q + q(q−1)/2 · rootRate) · 2^-256`, and `charge_fit` (:36) gives `charge q ≤ q · 8251/1000 · 2^-256` for `q ≤ 2^127`, so `charge (Q−2)` is of order `Q · 2^-256` under `hi`. Confirmed by namespaces and import lines (docs/TOP_OF_CHAIN.md, section 3); what remains is confirmation by a build.
  - [ ] The top bound is stated for one opponent and one Q; `Submission.Security` quantifies over all adversaries and all Q ≥ 1. State the universally quantified form and list which premises of `security_of_ideal` (`src/Alias29ColumnContest.lean:563`) then remain. Listed by reading in [TOP_OF_CHAIN.md](TOP_OF_CHAIN.md) section 7 (family premise, `okRun`, prices, a keygen call floor, `hout`, `hcalls`, sizes); a corollary in this form with a single named coupling input is written on the public branch `bramcohen/amine` (not on `main`, not yet built).
  - [ ] price inputs at the top: `high` (only conditional suppliers found), `choose : Reentry.Ordinary2754.Guide` (`src/Uniform2754FinalMessages21.lean:78`), `four`, `three`, `other` (no numeric supplier found), `cap1`, `cap2`, `pool`. Near suppliers on `main` (read 24 December): for `three`, `creditDuplicates` (`src/Uniform2754FinalBoard21.lean:12`) with `billBound` / `pointSum`, lacking a numeric evaluation of the table cost; for `other`, `Interior.checked`, lacking a value for the outside edge and the identification of its residual with the one used here. `high` and `four` occur only as hypotheses. All four are finite computations, not open mathematics. Precise missing statements (read of 24 December, old point; nothing built): for `three`, a short bridge lemma equating `Triple.actualThree` with the total cost of `tripleRows` in the merged three-row chain (they differ only in a column shown to be zero), plus the per-row excess certificate that all nine `ChainThree*` theorems take as a hypothesis (25 rows; none discharges it); `creditDuplicates` alone is circular. For `other`, the split `residualSplit` into three interior terms plus the edge, with the edge bounded by a proved constant plus the late sum, which has only conditional suppliers; `Interior.checked` imports an excluded generated table and does not build from a fresh clone. For `high`, the four hypotheses of `Forest.sharedQuote` / `restoredQuote` / `trimQuote`. For `four`, a glue lemma at the posted level from `collectBill` with the per-band receipts (the existing suppliers conclude a downstream quantity that does not plug in), plus a concrete guide with its certificates. Every unconditional numeric bound for these on `main` is vacuous. One level down (same read): for `four`, `ChainRim.Direct` (`PackedRow.validated`, `src/Uniform2754ChainRimAges.lean:644`) and `Due` (`Radius.prunedDue`, `src/Uniform2754ChainRadiusProofJointLedger.lean:48`; `tenDue`) are proved on `main` with no hypotheses, so what is open is a numeric evaluation of the direct and duty prices (the row-charge and budget hypotheses of `prunedAllocation` / `Radius.allocation`, 26 rows, never called) and the posted-level glue. For `high`, the three quote theorems have no caller; `gap` and `complete` have no supplier, `late` has conditional per-endpoint reductions (`payLate`, `Physical.settle`) that are never invoked, and `enough` is tied to the choice of slip.
  - [ ] The step from there to `Certificate`: the chain in the private repository has two halves, one supplying the runs side and one supplying ideal security from a structure of physical rows. The join is one line and unwritten; nothing constructs the rows; both halves conclude at the 2,753 image, so both need porting for the new target (details in the private repository).
  - [ ] Make the statement parametric: the proof body (`mixed_horizon`, `src/Uniform2754FinalOuter.lean:49`) uses the thresholds only through `strong`/`usable` and `Laws`, so it ports once those and the literals above are arguments.

## 3. The other certificate fields (statements about the three program images)

`Certificate` has eight fields (`src/ShrincsGolf/Statements.lean:69-78`); `security` is handled in section 2, and this section covers the other seven. None of these seven fields is concluded on public main for any candidate. `admission` is decidable (`src/ShrincsGolf/Statements.lean:18`). It is reported proved for the in-Lean (2,755) candidate in the excluded module `Alias29Images`, which is not on main and does not build from a fresh clone; `tables/EXCLUDED.csv:215` records only the exclusion (module name, size, density), not the proof. No theorem on public main concludes `candidate.Admission`. For the 2,753 fallback and the 2,752 candidate no field is stated.

- [ ] 3.1 `admission` for the 2,753 images
- [ ] 3.2 `completeness`
  - Near-suppliers on `main` for the in-Lean (2,755) candidate (read 24 December, not built): `keygenPhysical` (`src/Alias29SrVerified.lean:25`) concludes that the keygen run outputs the ideal plan `Pk.kgPlan (publicTree sk)`, for every secret key and oracle; `SignPhysical.run` (`src/Alias29SignPhysical.lean:29`) concludes that the sign run outputs the ideal plan `d.program`, but only under a hypothesis `h : Links d (initialState candidate .sign (sk,msg)) top P` (structure at `src/Alias29SignExec.lean:27`), for which no producer was found on `main`. Gap: no theorem on `main` says that verify accepts an honest signature, and the sign half is conditional on `Links`.
- [ ] 3.3 `compressionBudgets`
  - What it requires (`Submission.CompressionBudgets`, `src/ShrincsGolf/Statements.lean:29`): for every secret key and each budgeted program (keygen, sign), a moment bound over a uniform message and the random oracle, E[2^(16·N/budget)] ≤ 2^16, where N is the compression count of the honest run; a pointwise bound N ≤ budget would imply it.
  - Near-suppliers on `main` (read 24 December, not built): `Alias29.Signing.sign_moment` (`src/Alias29Retry.lean:67`) concludes `rate BUDGET_SIGN ^ (tree 3 + fee 3) * rate BUDGET_SIGN * V n 0 < 2^16` under `RetryBound V`; `Alias29.SearchCost.keygen` (`src/Alias29Concrete.lean:50`) concludes an expectation `𝔼 o, z 7 ^ (…) < 2^16` over an abstract search cost, not over the image. Gap: no link from these moment lemmas to the honest run of the candidate.
  - Caution: `keygenPhysical` (`src/Alias29SrVerified.lean:25`) bounds keygen compressions by 491,162, which exceeds `BUDGET_KEYGEN` = 395,263 (`src/ShrincsGolf/Parameters.lean:16`), so it does not give the keygen budget pointwise. `Cycles.fixed` (`src/Alias29Cycles.lean:73-75`) states only arithmetic: the closed expression `412*(steps 3+3)+35+410+12511+3` equals 394,883 and 394,883 < 395,263; the module says its theorems have no machine-execution premise or conclusion (`src/Alias29Cycles.lean:3-4`). No theorem was found on `main` bounding the keygen compression count of the image by the budget (to check what the budget clause requires: pointwise or moment). `Cycles.fixed` is closed by `decide +kernel` (`src/Alias29Cycles.lean:84`) and its 395,263 is a literal there, not tied to `BUDGET_KEYGEN`; `Signing.profile` (`src/Uniform2754Signing.lean:46-47`) has the same count with 380 compressions of slack (`tree 3 = 382369`, `tree 3 + 12511 + 3 + 380 = 395263`). `SearchCost.keygen` has the budget clause's moment shape for an abstract search cost, with no link to `compBlocks` (`src/Alias29Sim.lean:13`) of the keygen plan `Pk.kgPlan (publicTree sk)` and no caller found, so what is needed is a moment bound on the keygen plan's compression count over the random oracle, or a transfer from `SearchCost.keygen` to it.
  - [ ] A moment bound on the image's keygen compression count against `BUDGET_KEYGEN`, or a transfer from `SearchCost.keygen` (`src/Alias29Concrete.lean:50`).
- [ ] 3.4 `verificationCycles C`
  - [ ] choose `C`
  - [~] verify image (old in-Lean image only): 2 of 30 sections have a step theorem; 8 more share a label with sign routines whose theorems are stated for the sign image and would need generalising over the image before reuse. Step-level theorems for verify on `main` (read 24 December, not built): `Check.verify` (`src/Alias29CheckFull.lean:55`, `Runs Verify.image s 119` from `PC_CODE_check_hmsg`); `Fields.verify` (`src/Alias29FieldReturn.lean:98`, `Steps Verify.image s 283 397` from `PC_CODE_decode_hmsg_fields`); the hash-call block at raw addresses 4196, 4200, 4204, 4484 (`src/Alias29CallBlocks.lean:12-40`) with `Caller.verify` (`src/Alias29CallVerify.lean:27`); and `Pk.vfAt` (`src/Alias29PkPack.lean:16`), which places the keygen public-key chain code at `PC_CODE_vf_packed` in the verify image, so the image-generic `fold_run` and `pack_run` (`src/Alias29PkPack.lean:87`, :146) apply there (their hypotheses in the verify context not checked). The count "of 30" cannot be checked on `main`: the section list (`Sections.verify_CODE_*`) is defined in no module on `main`, only in the excluded image modules. Nothing for the 2,753 fallback or the 2,752 candidate.
  - [ ] the uncovered core: unpack, few-time verify, hypertree verify, path slots
- [ ] 3.5 `verificationCycleLimit` (arithmetic once `C` exists)
- [ ] 3.6 `verificationCompressionLimit`
- [ ] 3.7 `termination`: every run of all three images under the cycle limit
  - [~] keygen whole-run theorem for the in-Lean (2,755) candidate (`keygenPhysical`, `src/Alias29SrVerified.lean:25`; cycles < 2^36 = `CYCLE_LIMIT` via `src/Alias29Cycles.lean:74`); not reusable at a new image
  - [~] sign whole-run theorem for the same candidate, under `Links`, at fuel 2^26 (`SignPhysical.run`, `src/Alias29SignPhysical.lean:29`); not reusable at a new image
  - [ ] A producer of `Links` (`src/Alias29SignExec.lean:27`) for the in-Lean sign run.
  - [ ] verify whole-run theorem
- [ ] 3.8 Assemble `Certificate candidate C`

## 4. Submission gates (absolute; held behind the proof)

- [ ] 4.1 Size: at most 32 MiB and 1,000 entries (now about 528 MiB; scope not stated; the gate plan's union of 12 audit target groups is 543 MiB and 12,511 files, and the closure of the 55 roots is 12,195 modules: measured at a different date/scope; not reconciled)
  - plan for the source-size gate: [Uniform2754GatePlan.md](Uniform2754GatePlan.md)
- [ ] 4.2 Check time: at most 20 thread-hours (now about 35.5 h)
- [ ] 4.3 Memory: at most 24 GiB with no swap (one module exceeds it on Linux)
- [ ] 4.4 A fresh clone builds (generated modules reproducible from generators and checksums)
  - [~] warm trace books rebuilt in Lean by an elaborator from `Alias29Alphabet` instead of a stored 334 KB table (almogdepaz, PR 46, merged 24 December). Evidence: `src/Uniform2754ChainWarmProofTraceGenerate.lean`, `src/Uniform2754ChainWarmProofTraceBooks.lean`; isolated build 4 modules, 0 failures; the algorithm re-implemented independently and compared with the original file, 9 books and 144 bins agree. Not yet: the books are not linked to their catalogues on main (`TraceLink` needs 38 more files), and the contributor's count of modules with complete imports (4,658 to 5,163) is a count of imports, not of modules built.
  - [ ] to triage (lead): the private tree holds Lean modules that are neither in `src/` on main nor listed in `tables/EXCLUDED.csv` (a reader counted 5,653 of 17,619); `tables/README.md`'s two categories do not cover them; decide which are needed by the submission closure
  - [ ] import closure of `main` (script count at `390f024d4`, 24 December, no Lean run): of 27,159 import lines in 14,221 files under `src/`, 128 lines in 43 files name 123 modules that are not on `main`, not a package and not in `tables/EXCLUDED.csv` (families: `Uniform2754LateProductRate{Data,Fixed,Cells}*` 59, `Uniform2754IncompleteD1*` tables 28, `Uniform2754LateExactPrefix*` 11, `Uniform2754ChainFootprintSplitEightD0..D8` 9, `Uniform2754LateWeightedTable*` 4, `ChainOrderedProofNative…Q7*` 6, and two singles under `Uniform2754ChainLateProofDp*`). Each needs a generator and checksum, a row in `tables/EXCLUDED.csv`, or its importer removed. Also: 579 of the 1,925 names in `tables/EXCLUDED.csv` are imported by nothing on `main`; 4,456 modules on `main` are not reachable from the two lakefile roots through imports that resolve (the lakefile builds them through its globs list); the header of `src/Uniform2754Roots.lean` still says 2,081 generated tables against 1,925 in `tables/EXCLUDED.csv`.
