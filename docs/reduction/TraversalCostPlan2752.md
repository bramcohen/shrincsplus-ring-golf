# Cost plan: modules 2–5 against SignLogAtRequestTraversal2752.md (w2-request-route 631696bacc)

Base: w10-logcap-owner 1e5f0f82f9 plus the cap code (SignLogCode2752 at 3988e15fc8). No large `decide`.
Finite schedule checks go by constant capacity intervals (closed forms), not by enumerating 2N frames.
Each module is under about 250 lines, with one-file elaboration targeted under 60 s.

## Design choice that removes the "several realizations" inductions

State every traversal lemma for ONE run that *realizes* a logical heap `H`. Its conclusion is that the run
reaches a state realizing `next h H`, emits exactly `calls h H`, and stays within its own step bound. `next`
and `calls` are functions of `H` and `h` only. Determinism across physical / base / chosen, and across the
two owner runs, then follows by applying the same lemma to each run with the same `H`. No triple or paired
induction is needed, and the paired owner comparison reuses the single-run proof. The note allows this ("prove the two-run lemma
twice with a common, uniquely specified logical output").

## Modules, in dependency order

| # | module | content | lines | risk |
|---|---|---|---:|---|
| T1 | SignLogCanonCalls2752 | `L(s,n+k)=L(s,n)++L(E(s,n),k)`; Prefix gives TracePrefix with the canonical list; `Good`; step-invariant form; ordinary block has an empty list | 150 | low |
| T2 | SignLogPacketClass2752 | the five packet families (PRF, WOTS, lower tip/again/pair with treeAddr division, offers via OfferClass, ring 231 / menu root kind 5 / owner join kind 6) giving `permitted` | 200 | medium (kindRow expansion) |
| L1–L3 | SignLogLeafCommon{Prf,Chain,Store}2752 | strengthened builder: PRF turn, chain/round/mark-to-hash turn, fold last conclusion, export of the nine words at 0x80000+72f, common list and Good | 3×220 | high (opening the LowerLeaf inductions, plus the LeafOpen 0xb2008 prologue correction) |
| H0 | SignLogHeapSchedule2752 | site table (6 rows), frame and record addresses `A_i, L_i, p_i(r)`, disjointness, moduli ≤ 128, by constant intervals | 200 | medium |
| H1 | SignLogHeapWitness2752 | logical heap `H`: records, STEP/CUR, waiting stack, root chain maps; `Realizes l H s`; persistence | 250 | medium |
| H2–H7 | SignLogHeapRule{Seek,Tip,Scan,Root,Match,Append}2752 | phase rules 1–6, each as Realizes → Realizes next, common calls, own step bound, source-PC exclusion. Reuse the existing Head/Heap/Tip/Pair/Insert/Nonroot lemmas and add the missing edges from the inventory (pair return 44, advance 51, miss, full arm, generic tips/saves, row start 24) | 6×220 | high (the missing edges, stale placements if capfall1 fails) |
| H8 | SignLogHeapMeasure2752 | request recursion (height, remaining half-steps, partner or bucket count) and the waiting-stack induction from First | 200 | medium |
| H9 | SignLogHeapBudget2752 | allowances Q, T, D, the 312 ≤ 320 per reservation partition, terminal 300000, actual 10r+12 append cost (from the step index behind both_appends) | 220 | medium |
| H10 | SignLogHeapSearch2752 | predicate `I`, `Offers.Search`, `Seek` for the three rows (b = 2C, o as in the table, against work l), `SearchAfter` | 180 | low once H1–H9 exist |
| O1 | SignLogOfferCommon2752 | local priced_steps keeping the disjunction, decision split exposing status 4, companion loop_steps with common list | 200 | medium |
| R1 | SignLogLowerReports2752 | three realizations, Reports and Clean for HT2/HT1/HT0 (the replacement for module 3 and module 4 lower) via reports_of_returns and same_target | 200 | medium |
| W1–W3 | SignLogOwnerTrace{Ring,Menu,Offer}2752 | model-side Good through ring rows (three sites), menu misses, owner offer, terminal cases (module 4 owner) | 3×200 | medium |
| W4–W6 | SignLogOwnerHeap{Menu,Offer,Stop}2752 | owner heap rows with interleaved menu certificates (≤ 4480 fills), offer and cuts, PairedStop and owner_row seek (module 5) | 3×250 | high |
| A1 | SignLogAtRequest2752 | module 7 assembly with FailureCounts | 100 | low |

Total about 5,500 lines in 30 modules. That is a multi-day job for one writer, and several modules can run in parallel:

* Independent now: T1, T2, H0, O1.
* After H1: H2–H7 can go to separate writers (one per rule), since they share only H1.
* L1–L3 depend only on T1. W1–W3 depend only on T1 and T2.

## Suggested split and first steps

* opus-c1 (me), now: T1, then H0, then H1 (the interface every rule module needs).
* Another writer: T2 and L1–L3 (leaf).
* After H1 lands: H2–H7 spread over the available writers, then H8–H10, O1, R1.
* Owner (W1–W6) last, and only after H1–H9, because its heap rows reuse them.

## Open risks to settle before writing those modules

1. capfall1 (four modules possibly stale against the 80-word cap). If any fails, it is cap fallout and must be
   fixed first, because H2–H6 reuse them.
2. Phase rule 4 needs the root-helper return contract (`0x3c18` → 44 or 51), and no lemma states it yet.
   It is the riskiest unknown in H4/H5.
3. The `Realizes` choice: confirm with worker 2 that a logical-successor single-run statement meets
   "common next heap or the same stop case" for both the base/chosen pair and the paired owner.
