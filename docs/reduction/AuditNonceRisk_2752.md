# Audit of NonceRisk2752.md (worker 22)

Sources only. Note read at ab69e295ca on bramcohen/astra-w22-nonce. Lean read at the branch tip 6516ef5dca (based on main 070f0b3a2d): Uniform2752NonceReplay, NonceSlots, NonceTransfer, NonceGrid, NonceRisk, NonceRow. No build was run. No sorry, axiom, admit or native_decide text in src/Uniform2752Nonce*.lean.

## 0. Verdict

The first-launch marking and the midSlot coupling are logically sound as arguments, and both have a Lean skeleton that is proved. The skeleton is purely combinatorial: every physical step is a named hypothesis (fields of RealFacts and ServiceFacts, and the binders PM, activity, rare, goodMap of hI). So the Lean proves "the named physical inputs imply hI and hK", not the inputs. The note says the same in its first and last paragraphs. All numbers in the note recompute exactly. I found no mismatch.

## 1. First-launch marking

Note: mark p at z when some w in the same fibre of the deletion has I_p; take the earliest actual launch at p on w; show z reaches the same call; conclude that marked places on one z have distinct (sign ordinal, launch ordinal) pairs.

Lean:

- NonceReplay.throughLaunch (16): from trace (a deleted cell read before stop is an external ask), gateCoverage (such an ask, if not released, is an input event), grantLocality (nothing released before stop), clear (no input event before stop), equal initial states, and step (equal states stay equal across a step that reads no deleted cell), conclude run w i = run z i for all i ≤ stop. The first four give "no deleted cell is read before stop", which is the note's strict prefix exclusion, and the induction is the note's replay. MATCHES. The conclusion is equality up to and including arrival at the call, and uses nothing about z after it: no success, usability or budget on z. MATCHES "we do not need the status of the marked visit on the new completion".
- NonceReplay.ordinalInj (74) and NonceTransfer.distinct (44): injectivity of ord from atCall (ord p) = some p. The point that makes this valid is that atCall is one function for the whole z, not indexed by p, while path p false and path p true are the witness's and z's runs. RealData has exactly that shape (19 to 26), and RealFacts.payment (41) is "if the two paths agree at stop then atCall (ord p) = some p". So different witnesses w_p for different p are allowed, and the collision argument takes place on the single path of z. MATCHES "on one z the ordinal pair identifies one PC occurrence and one position".
- NonceTransfer.offBound (96): card of marks ≤ 26·2^40, from 2^40·15. MATCHES kc_unusable_le's use.

The weakening the note stresses is real: nothing in RealFacts asks that an earlier failed visit at p would succeed, or that the launch be the winning one. The marked launch only has to exist on w and be the earliest at p.

What the argument rests on, all as hypotheses: the trace classification (no internal read of V_p before the launch), Q.isQ and gate routing at all five genuine addresses including unexamined nonces, grant locality, Clear on w, and the link from PC, payment count and position to visits. The note lists the same.

## 2. midSlot coupling under within-z agreement

Note: on a usable z compare z's own real and Run configurations step by step up to the sign node, stopping at the first uncached Mid at p; across w and z compare only public histories and replies.

Lean:

- NonceReplay.untilMid (40): agree is a predicate of one index (one z). From agree 0 and four step rules, either agree holds through i, or there is u < i with mid u and agree through u. The four rules are: fresh and input gives mid (localRecordRecovery); a sign step preserves agree (writer); fresh without input preserves agree (coupled); neither sign nor fresh preserves agree (other). The case split is exhaustive: every u is a sign step, or fresh with input, or fresh without input, or neither sign nor fresh. MATCHES the three bullets of the note.
- The coupled rule is where coupled_gridP (ReaderGridP2752 57) is meant to be applied at z, with the induction equality on z as its hypothesis. No statement transports a prescription or a suffix tape from w to z. The only use of w is inside localRecordRecovery (Clear on w restricts a new input event on z to a middle hit at p). MATCHES "equating suffix tapes or transporting Presc across copies would be unjustified".
- NonceSlots.Paid (14): a sign node with 3115008 star slots immediately before it. NonceSlots.charge (18) and NonceTransfer.onBound (82): 119808·card P ≤ card star + 119808·card mid. onBound takes untilMid's first branch to padding (a full block before the sign node) and the second to middle (the stopping step is a mid step of z's own service data that decodes to p).
- Injectivity. Blocks of two sign nodes cannot overlap because of apart (a sign node is not a star), which is the note's "the earlier sign node would itself be an ask". Places sharing a sign node are separated by the launch ordinal through ordinal and distinct. Middle hits are separated because decode is a function of the step. mid and decode belong to ServiceData of z and are not indexed by p. MATCHES padInj and midInj.
- Arithmetic: the Lean separates at most 15 places per sign node, and 15·119808 ≤ 3115008 = 26·119808. The note says fib26; 15 is the tighter count and is enough.
- NonceGrid.hK (18) sums onBound over live exteriors and offBound over the rest, giving the term 3115008·2^40·ε·C. MATCHES the stated hK.

## 3. hI

NonceRisk.hI (21): binders PM (a counting identity on each fibre with a multiplicity), cover, activity (an issue at p gives a full-list repeat on the fibre), rare (bad copies at most C/2^1500), goodMap (on a good copy the repeat fraction is at most 119808·floorQ). Conclusion is the displayed hI_pop with marks counted by places. I checked the counting by hand: a good copy with an issue lies in a marked fibre containing a good point, PM with the constant function gives the fibre size as multiplicity times card V, and the repeat count on that fibre is at most 119808·f times the fibre size. Bad copies are paid once by rare. MATCHES "Bad paid once". G is not required to be constant on fibres in the Lean.

## 4. Numbers recomputed

All exact unless marked.

- D = 131·2^121, m = ⌈2^64/131⌉/2^185: D·m ≤ 1 + 130/2^64 < 1 + 2^-56, and m ≤ 63f/64.
- Fifteen peels from t = 1/256 with factor 65/64 stay below 1/128, and (1 + 2^-56)·t/(1 − t) ≤ 65t/64 at each. exp(1/128 − 4096) < 2^-4095 (floating check, margin about 1800 bits).
- 2Dm(e − 1) < 6. exp(6 − 2048) is about 2^-2946, below the 2^-2042 used. 2048·B·f = 2^31·f = L.
- 4L²·2Bf·2 = 2^86·f³. At λ = 2^150 the log moment is 2 and λ(f − m) ≥ 65536.
- 2^37·384·300·8·D² < 2^320 and 2^320((2D+1)·2^-4095 + D·2^-2042) < 2^-1500.
- Table: enumerating ranks a² + t as stated gives halves 25,25 / 17,17 / 15,15 and quarters 5,5,5,5 / 5,4,5,4 / 4,4,4,4 at caps 616, 274, 211, and coefficients 81920, 77824, 119808.
- 26·119808 = 3115008. (125·64 + 6)·4 = 32024.
- The three words decode as JAL x1 with targets 0x74c0, 0x7c28, 0x840c from 0x718c, 0x7244, 0x72fc. 0x00f00393 is ADDI x7, x0, 15.
- Uniform2752NonceRow.bucketMoment (57) states the exp 6 bound under size·p ≤ 2(1 + 2^-56). Other tail lemmas (NonceExp, NonceTails, NonceUnion) were not read.

## 5. Cited names located

hI_of_vp_fibers (ReaderResidual2752 519), kc_unusable_le (87), kc_usable_le (117), hKb_of_markers (161), residual_pop (591), installedPath2752_gates_pop (623), Population.grid_risk (Uniform2752ReaderPopulationGrid 46), grid_slots (60), coupled_gridP (ReaderGridP2752 57), slot_steps (SignLogCapSlots2752 26). HitDQ is at ReaderGrid2752 54. NOT LOCATED on this branch: SignLogImage2752.sub_eq (searched src/SignLogImage2752.lean; the note places it on bramcohen/w2-a5-integrate, which I did not fetch).

## Not checked

- Build, axiom report, time and memory.
- The SHA-256 of the image and the instruction words against SignLogCode2752 on w2-a5-integrate. I only decoded the words the note prints.
- The concentration argument of "Independent check of G" beyond its arithmetic: independence by packet separation, the peeling structure, the choice of lines at degree seven, and the count 2^37·384·300·8 of tests.
- The statements of hI_of_vp_fibers, kc_usable_le and grid_slots against the note's instantiation (splitP, fib26, padInj, midInj binder names).
- QData.Hit in Uniform2752CoupledQuarter, Mid in Uniform2752PlayerResidual, Coupled in Uniform2752PlayerPathCases.
- The referenced notes Uniform2754WorkerThreeNonceRisk, ReaderProjectedMarkers2752, ReaderR9Proof2752, SignLogAtRequest2752.
- Every physical hypothesis named in RealFacts and ServiceFacts. None is discharged on this branch.
