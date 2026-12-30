# Audit of R9aFields2752.md (worker 21)

Sources only. Note and Lean read at the tip bd776a5b80 of bramcohen/astra-w21-fields (primary gave no commit; the note is 343 lines there). Lean files: ReaderFieldsRender, Sources, Buffer, Retained, Offered, Panel, Agreement, Installed, Determinism, Isolated, Saved, Template (all with suffix 2752). No build was run. No sorry, axiom, admit or native_decide text in src/ReaderFields*.lean.

## 0. Verdict

Every Lean file the note names exists and its statements say what the note says they say. No mismatch found. The note is careful about scope and the Lean agrees with those limits: the local field assembly and the buffer equality are proved for a retained visit; turning that into Trial.Offered needs either an installed family with an agreement proof (explicit parameters) or the fixed-oracle panel, whose definition depends on the hash. Which of these is a legitimate preparation is left open by the note itself.

## 1. Statements against the note, section by section

Quantifiers and boundary, constructing the array:

- ReaderFieldsRender2752: render (22), numeric (25): if u satisfies Ranges and v agrees with u below 144, then render k v o is some (pack w) with Fields w (hu.head.attach (o.fields k)). MATCHES "values outside [0,144) are immaterial".
- ReaderFieldsSources2752: Reads (15), Reads.array (26), collect (37), collect_eq (45): under Ranges of the input and the four head projections, the collected array equals OwnerFinish.input below 144.
- Reads.array guards, read from source: 0 salt; 2 left; 3 right; [48,69) bank; [134,138) nonce; 138 ring; 139 root; [140,144) leaf; everything else saved. collect takes left and right from the records at the half sibling of x17 and the quarter sibling of the half, bank from lowerValue at winningMark, ring from the 32-bit word at quarter + 48. MATCHES the bullets.
- Index arithmetic rechecked: 48+21 = 69, 69+22 = 91, 91+21 = 112, 112+22 = 134. The indices of [0,144) not covered by an explicit guard are 1, [4,48) and [69,134), 110 in all. Indices 48 to 132 are 85 values.

The descending cursor:

- cursors (Render 14) states the five endpoint equations for every k. Recomputed with a = k mod 2, b = k div 2: the block counts are 7−b, 8, 9−a, 8, 4+a+b, summing to 36 for k = 0..3, and the endpoints are 180, 173+b, 165+b, 156+a+b, 148+a+b, 144. MATCHES.
- tail_sources, r.source and r.unique are cited from SignLogActualSiblings2752 and SignLogSelectedSources2752; not reopened here (tail_sources was located in my worker 16 audit).

Binding the returned buffer:

- ReaderFieldsBuffer2752: returned T is some of the read output (18). all_paths (21): for an arrived halted T and any Offer arrived from the same entry under the same hash, every Tail q gives returned T = some (pack (f.ok.head.attach q)). fields_iff (32): the universal-Tail conclusion for a payload is equivalent to payload = returned T. MATCHES, including "even without Retained".
- ReaderFieldsRetained2752: KeptHead.assemble (35) gives one v before the universal Tail; KeptHead.buffer (49) gives r.payload = returned T. Hypotheses are Front, Launch, Held, RootWordsAt and the arrivals. MATCHES "the physical arguments are explicit".
- ReaderFieldsOffered2752: offered_iff (33) rewrites Offered as an arrived Offer together with "retained p implies panelCall = returned T". payments_of_buffers (45) substitutes it into Payments. MATCHES.

The obstruction in the first section (a panel whose payload is constantly none) is prose. It is consistent with fields_iff: the conclusion holds exactly when the payload equals returned T, which is some.

A panel from a fixed family:

- ReaderFieldsPanel2752: CallArgs (history, message, view, ticket), install, installed (36), unsupported (44), exists_iff (49): a panel agreeing with the family exists iff equal arguments give equal returned buffers. MATCHES the displayed criterion in both directions.
- ReaderFieldsAgreement2752: savedSlot (20) is n = 1 or [4,48) or [69,91) or [91,112) or [112,134), exactly the note's five ranges. Agree (24) compares salt, left, right, bank, nonce, ring, root, leaf, and saved only on savedSlot. Agree.values (35), Agree.packed (41), install_of_reads (62). MATCHES "sufficient only".
- ReaderFieldsInstalled2752.offered_of_install (29): Trial.Offered from bind, agree, panel = install, and the current public argument being c j when p is retained. The family c, T and the agreement proof are parameters. MATCHES "remain explicit parameters".

Determinism:

- ReaderFieldsDeterminism2752: common_queries (26) needs agreement only on queries in both query lists. Reached (39) is Arrived and Halt. Reached.unique (42), fixedReply (47), fixedPanel (55, replaces only payload by fixedReply sk h m), Trial.offered_fixed (58). MATCHES.
- Scope, as the note says: fixedPanel takes the hash as an argument, and offered_fixed requires b.panel = fixedPanel base w.sk w.h. So the panel is fixed per (sk, h), not per sk. Whether a preparation may depend on h is the open point; the Lean does not settle it.

Saved triples and the isolated comparison:

- ReaderFieldsSaved2752: revealed, savedValue (below 48 the triple of the isolated seek state; then ht0 at i−69, ht1 at i−91, ht2 at i−112), Front.lowSaved (31), Front.upperSaved (35), Front.savedSlots (44): for every savedSlot i the triple at the callback state equals savedValue. 110 equations. MATCHES.
- ReaderFieldsIsolated2752: isolated_eq (18): two prefix executions from the same start to typed returns of the same profile, with hash agreement on common queries, give equal typed signatures. isolated_head (29) gives equal guard, marks and ringNonce for two attached offers. Step counts n and m are independent. MATCHES "avoid requiring equal step counts".

Common owner entry:

- ReaderFieldsTemplate2752: paidFromTemplate (29) takes OwnerStartup sk m g for a reference oracle g and builds the traced search under h from the template evaluated under g. equal_seek (60) needs equal length and agreement on permitted queries. MATCHES, including the equal-length restriction.

## 2. Observations

1. No ReaderFields theorem is applied outside these files on the tip (searched offered_of_install, offered_fixed, paidFromTemplate, isolated_head, Front.savedSlots, KeptHead.buffer). The assembly is not yet connected to a concrete family or to Prepared.
2. The note's base line cites SignLogRetainedHead2752 at 1ab5c7da2 and the Offered statement at 0e6085813. I did not verify those pins.
3. The salt example (two sequences starting at 0 and 1 meeting at salt 1) is prose and shows only why intersection agreement is not automatic. No Lean statement.

## Not checked

- Build, axiom report, time and memory.
- Any proof body. Statements only, plus the definitions of Reads.array, collect, savedSlot, savedValue, returned, Reached, fixedReply, fixedPanel.
- OwnerFinish.input, expected, replacement, Ranges, winningMark_bank and the "do not read a stale pre-callback triple" point.
- SignPathCursor.top_count, lower_count, owner_height.
- Front, Held, Launch, KeptHead, Retained, HeadTrail, Prior and the service types Trial, PanelData, Panel, Offered.
- ReaderWriterReceipt2752.from_offer, same_bytes, Arrived.halt_post, Issue.glue, CapIssue.stopped.
- SignLogReaderFields2752.lean, which is on the branch but not named in the note.
