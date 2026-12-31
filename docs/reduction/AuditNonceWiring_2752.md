# Audit of the NonceRisk wiring design (worker 22)

Sources only. The design is the section "Connecting the physical suppliers" added to NonceRisk2752.md by c337cce418, with the later paragraphs and the integration checklist as they stand at the tip f39df76bac of bramcohen/astra-w22-nonce. Lean read at that tip: Uniform2752NoncePhysical, NonceGate, NonceRecords, NonceInputs, NonceInstalled, NonceCoverage2752, LocalRecordCuts2752, and the statements they use in ReaderPMPhysical2752, ReaderPMDeep2752, ReaderPMQuarter2752, Uniform2752NonceRisk, NonceGrid, NonceTransfer. No Lean build was run. No sorry, axiom, admit or native_decide text in the seven modules read in full.

## 0. Verdict

Every sentence of the design that names a Lean step MATCHES a statement at the tip, and the proofs I read are complete. The wiring removes two hypotheses from the earlier interfaces: the PM sum premise of hI (now physical_pm) and the two derived fields coverage of RealFacts and recovery of ServiceFacts. Everything in the note's own list of remaining parameters is still a hypothesis, and no instance of LaunchInputs, ServiceInputs, RecordRun or FirstAsk exists in src. So installedK and physicalIssue are conditional theorems. Allowance, not a proved bound.

## 1. Physical projection (NoncePhysical)

- projection and tuple (56, 59) are retained and values of the PM modules at quarter_book hb and deepAtPlace p (compute p). deepAtPlace (22) applies compute to the restriction of the table to DeepDomain D. MATCHES "define deep by a function on the deep restriction".
- actualCells (25), proof read: compute_deep (ReaderPMDeep 44) identifies the value on the masked table with the value on the genuine one. MATCHES.
- physicalIssue (63), proof read: it is hI with the cell count taken to be the cardinality of the set where projection equals t and tuple equals 0, and the sum identity supplied by physical_pm (ReaderPMPhysical 38), whose right side has exactly that cardinality. MATCHES "the zero-tuple cell count in physical_pm is exactly mult, so hI takes its sum identity directly". Remaining hypotheses of physicalIssue: issued, activity, rare (at most card / 2^1500), goodMap (at most card · 119808 · floorQ).
- outside (34), proof read: equal retained projections give equal deep values and equal erased tables, and off the tuple cells eraseTuple is the table itself. MATCHES "equal replies away from the tuple".

## 2. Gates (NonceCoverage, NonceGate)

- Data.all_five (NonceCoverage 41) for an index i < 4 · owners p and v : Fin 5; tupleGate (NonceGate 23) applies it at siteIndex p j.1. MATCHES.
- first_read (NonceCoverage 57): at a run step whose ask is a quarter ring query, not cached, with the first operand's zero unavailable and genuine, InputEvent holds. FirstAsk (NonceGate 31) packages those premises with missing conditional on not released; FirstAsk.fires (45) proof read.
- gateCoverage (58), proof read: uses Nat.find on the deleted reads, so first is invoked only at the least deleted index. MATCHES "only the earliest deleted read needs this implication".

Observation on gateCoverage. Its proof ends by contradiction with clear. So under trace, first, grant and clear together there is no deleted read below stop at all, and the coverage field is obtained vacuously. This is consistent with the comment in the source ("The first one already contradicts the clear witness") and is not an error, but it means LaunchInputs is only satisfiable where the unreleased prefix before stop contains no deleted read. Whether the physical stop is placed that way is in the "Not checked" list.

## 3. Records (LocalRecordCuts, NonceRecords, NonceInputs)

- LocalRecord.replay (LocalRecordCuts 9): two runs of a transition that depends on the table only through its read set agree as long as the tables agree on the reads. RecordRun.agree (NonceRecords 38) applies it with outside; the field misses says every read of the left run avoids the tuple cells. MATCHES "transports every isolated record computation whose visited reads avoid deletion".
- RecordTests.before and after (53, 56) are one test applied to the two final states; same (59) proves them equal. localRecordRecovery (74), proof read: classify gives hit or after, after is rewritten to before, clear excludes it. MATCHES "eliminate the unchanged-event case by Clear" and "define the test predicates on both endpoints before observing the service event".
- LaunchInputs.real (NonceInputs 28) and ServiceInputs.service (54) build RealFacts and ServiceFacts; the only derived fields are coverage and recovery. All other fields are copied from the inputs.
- recoverCuts and recorded (LocalRecordCuts 49, 76) exist. The note's last sentence of that paragraph, that verifier cut recovery alone would not imply agreement of service gates, is a remark with no Lean counterpart. NOT LOCATED as a statement.

## 4. installedK (NonceInstalled 17)

It is hK applied to (launch z).real and (service z h).service, over Marks π issue z with place Subtype.val. Conclusion: 119808 · Σ places ≤ Σ star + 119808 · Σ mid + 3115008 · 2^40 · ε · |Ω||R||S|. 3115008 = 26 · 119808. MATCHES the checklist sentence "uses the marked subtype's place in both fields".

## 5. The integration checklist

Each of the four bullets lists hypotheses that are present as binders or structure fields: idx, a, F, ψ, hb, compute (bullet 1); issued, activity, rare, goodMap (bullet 2); the FirstAsk constructor arguments, clear, init, step, payment (bullet 3); RecordRun fields, classify, writer, coupled, other, ordinal, padding, middle, stars and middles (bullet 4). MATCHES. I found no parameter of installedK or physicalIssue that the checklist omits, except size (the fraction ε of non-live Ω) and apart (a sign is not a star), which the fourth bullet covers only loosely as "unusable fraction" and not at all.

## 6. Branch references

Commits 5ea23b00ae (PM branch) and 664edcad44 (menu branch) exist in the public repository. Neither is an ancestor of f39df76bac; the ReaderPM modules are present in the tip as files.

## Not checked

- Lean build, axiom report, time and memory.
- Proof bodies in the ReaderPM modules and of hI and hK (hI and hK statements were compared in my earlier NonceRisk audit).
- Whether the physical stop, deletion and release predicates satisfy LaunchInputs, in particular the observation in section 2.
- Whether any physical record computation satisfies RecordRun.locality and misses.
