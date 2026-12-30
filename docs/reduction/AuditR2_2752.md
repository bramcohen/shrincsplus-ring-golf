# Audit of R2Indicators2752.md (worker 17)

Sources only. Note read at 72c7b1adaf on bramcohen/astra-w17-r2-indicators. Lean read at the branch tip 6806c2500b (based on main 070f0b3a2d). No Lean build was run here; "proved" below means a complete proof term is present in the file and a text scan of the files named found no sorry, axiom, admit or native_decide.

## 0. Verdict

The domination argument is sound and each step has a Lean statement. The bound is on the event, with no conditioning and no binomial claim for the stopped count. Adaptivity of the join queries is handled inside the model: join queries are a function of the two completed child lists only, and Causal and freshness for the join are proved, not assumed. "Unconditional" holds relative to a RootModel. A RootModel for the owner is constructed; for the upper layers the RootModel, its old-shortage bound and its correspondence with the signer are fields of R3uStep2752.LiveRow, so they are inputs. The price is 0 uG by exact arithmetic, which I recomputed. Two points where the note and the Lean differ are in section 5; neither breaks the bound.

## 1. The qualification and the permutation

- The example is correct. One fair bit, then a second only after a one: the count of ones is 0 with mass 1/2, against 1/4 for two independent bits.
- SignLogCapSlotCouple2752.lean: Causal (line 51) is dependence of ask t on slots s < t only. FreshAt (56) is "ask t w = some q and no earlier slot asked q". stepSwap (61) swaps nondraw cell q with pad cell t exactly under that guard and otherwise does nothing. This is the note's step.
- coupleEquiv (217) is an Equiv.Perm on (Q → Ans) × (Fin T → Ans). coupleEquiv_fresh (223) gives the slot value z q at every fresh slot of the coupled tape, for all slots at once. pr_coupled_le (233) is the resulting inequality. All three are proved.
- R2Coupling2752.lean: exchange, readerPerm and readerPerm_fresh give the bijection (v,p) to (w,(z',d)) of the note, with Pad = Tape n and Rest = (sp.N → Ans) × Table (2^256). couplingOfCausal builds Coupling (J → Ans) (Tape n) (failsOn sp out) event from Causal ask and the transfer hypothesis exactly as the note's last section states. MATCHES.

## 2. Adaptivity of join queries

SignLogCapNondraw2752.lean, joinNode (737):

- Slots are laid out left child, right child, then newCap join slots. For a join slot the question is pkt applied to entry t − T_LR of (disc agree xs ys (stopStep xs ys)).take newCap, where xs and ys are the child lists read from the earlier slot intervals. It does not read any join output. So the kth join query cannot depend on the answer to an earlier join query in the same node. This is the note's "computed entirely in an earlier slot interval".
- causal for the join is proved in the constructor (865), from the children's causal fields.
- always_fresh for the join is proved (hfresh_fn, 778 to 843): against earlier child slots by disjointness of regions (hdisjLR, hdisjPkt), and against earlier join slots by disc_nodup on duplicate-free child lists (slot_spec) together with injectivity of pkt : V × V ↪ Q. This is the note's "disc visits each matching index pair at most once".
- If a child evaluation fails, the join asks nothing (the match returns none), which is the note's "leave its slots inactive".
- coupled_eq (892) and slot_entry (968) are proved in the constructor. unaryStep proves the same fields (638, 652, 653, 699). singleTip and doubleTip likewise define them.
- RootModel.causal (1293), always_fresh (1306) and raw_coupled_eq (1357) are theorems derived from the two children and region disjointness.

What the join model takes as hypotheses: disjoint child regions, pkt injective on pairs of decoded values and disjoint from the child regions, and dec respecting the low 119 bits. These are the "disjointness and injectivity requirements" the note names. They are discharged where a model is built, not in this file.

The model is eager: each child list is computed to newCap before the join. The signer is lazy. The note covers this by comparing the demanded prefix with the eager list afterwards. In Lean that comparison is not proved here; see section 4.

## 3. Pointwise domination and the bucket bound

- R2RootSlots2752.lean: old_width_eq (oldChild = oldWidth by cases), oldSlots from oldLeftSlots and oldRightSlots, slot_label (uses slot_entry and label_mod_left, label_mod_right), prefixOverflow (a set seen of at least 257 indices below oldChild on one side with one residue), prefix_transfer (fresh agreement sends prefixOverflow to oldOverflow, through raw_coupled_eq and stopped_hits), rootCoupling, and prefix_overflow_le: pr prefixOverflow ≤ deltaCap. MATCHES the note's injection of witnesses. No monotonicity or independence across sides is used.
- R2Indicators2752.lean: old_child_le, oldOverflow, old_overflow_le, oldBucket (Bucket l n against allowance l), stopped_hits. MATCHES.
- CapRowBounds2752.lean: label120 (123), label120_pr_le (128, bound 1/m + 1/2^120), bucket_overflow_iid_le (408) with the stated right side 2 m (1 + 1/m + 1/2^120)^c / 2^257 for two injections Fin c ↪ ι, deltaFormula (448, at rowChildCap), deltaFormula_lt (460, certificate by decide +kernel), deltaCap (66), rowMod (434), rowChildCap (441). MATCHES.
- Table. oldChild is 9667, 10611, 9270, 10988 and rowMod is 128, 124, 78, 90. MATCHES. Exact rational recomputation of 2 m (1+p₀)^c / 2^257, as log2: Owner −140.47 at c = 9667 and −111.47 at rowChildCap 12250; HT0 −126.09 at 10611 and −112.31 at 11800; HT1 −79.35; HT2 −74.34. All are below the ceilings 2^-111, 2^-112, 2^-79, 2^-74. The margins at rowChildCap are under half a bit, as designed.

## 4. Allowance versus proved bound

Proved, for any RootModel M over sp.N:

- R2Enlarged2752.flagged_bound: pr flagged ≤ pr M.rootOldShortSlot + (1/2^79 + deltaCap), given at most 2^40 repeat pairs. flagged is "root not Good, or ovfOf". The coupling is fullCoupling, through ovf_transfer on good roots and old_transfer on bad ones.
- R2Price2752.reader_upper: with Upper k M.rootOldShortSlot, pr flagged ≤ loss (k+1). reader_owner: with Owner 722181 (profile u) M.rootOldShortSlot, pr flagged ≤ loss 0. reader_pair_count gives the 2^40 from M.T ≤ 2^20.
- Arithmetic recomputed exactly. 2^-(e-8) − 255·1023/2^(e+10) = 1279/2^(e+10) for e = 41, 46, 52, and 2^-74 + 2^-87 + 2^-79 is below it in all three. Owner: 39·1023/2^46 + 2^-79 + 2^-111 ≤ 39/2^36 + 2^-80. Rates.loss (Uniform2753ScreenRates 48) is unchanged. Increment 0 uG. MATCHES.

Inputs, not proved on this branch:

- For upper layers, R3uStep2752.LiveRow has fields root (the RootModel), slots (T ≤ 2^20), old (Upper k root.rootOldShortSlot) and completed (a good root with no overflow and a lost scan is impossible). stepFacts takes a supply of LiveRow. I located no construction of an upper RootModel or of a LiveRow. This is the note's "remain separate inputs".
- For the owner, SignLogOwnerModel2752.model builds a RootModel from an embedding Ports u ↪ Q. Not audited here.
- The link from the lazy signer's overflow to ovfOf or prefixOverflow of the eager lists is inside LiveRow.completed. It is not a theorem.

## 5. Differences between note and Lean

1. Route. The note's main path is old slots with UpperInput.coupling, UpperEvents.bound and JoinTails.any_short_le. The Lean has that path as constructors (upperOfCausal, ownerOfCausal, oldBucket) whose transfer is a hypothesis, and nothing on the branch calls them. The path that reaches R3uStep2752 is the note's "alternatively" path: enlarged childSlots at rowChildCap, slot_bucket_le, ovf_transfer on good roots, old_transfer on bad roots, then upper_sharp, which calls any_short_le directly. prefix_overflow_le is likewise not used downstream.
2. Repeat term. The note prices repeats at 2^-91 against the separate 2^-86, and says the owner repeat plus overflow is below 2^-80. The Lean path prices repeats at 1/2^79 (2^40 pairs at 119 bits). That exceeds 2^-86 and 2^-80 on its own. It is absorbed by the slack 1279/2^(e+10) at HT and by 39/2^36 − 39·1023/2^46 at Owner, so loss is still met.
3. The note says the old-only construction must not assume success of unrequested enlarged outputs. prefixOverflow as stated requires rawPhys z = some, which is success of both eager children to newCap. A signer overflow on a tape where an eager child fails is therefore outside prefixOverflow. In the route actually used this case is "root not Good" and is paid by old_transfer, so there is no gap there. It would be a gap for a proof that used prefix_overflow_le alone.

## Not checked

- No build, no axiom report, no timing or memory.
- Proof bodies of coupleAux, old_transfer, ovf_transfer, slot_join and the Upper and Owner bounds were not read line by line; statements only.
- singleTip, doubleTip and unaryStep field proofs were located, not read in full.
- SignLogOwnerModel2752 and its discharge of the disjointness and injectivity hypotheses.
- Whether the signer's joinPacket bytes realise an injective pkt on pairs with all operand bits, including the high bits of the 129-bit owner endpoints. The Lean takes pkt as an embedding.
- R2Enlarged2752.md, R2Models2752.md, R2Payload2752.md and R3uIssue2752.md were not read.

## 6. Correction (added with the second worker 17 batch)

Section 0 and section 4 said that no construction of an upper RootModel was located. That was wrong; my search output was truncated. SignLogUpperTrees2752.model (line 87) builds RootModel Q Label (index k) from an embedding Ports k ↪ Q, and it is present at 6806c2500b. SignLogUpperRoot2752.root_upper (47) and slot_bound (SignLogUpperTrees2752 101) are there too. The statement about LiveRow was correct at 6806c2500b. At the later tip 29014e53fe a LiveRow is constructed by R3uLive2752.machineLive from the upper model, with one hypothesis: each zero carries a full block and a PaidMiss. See AuditW17Batch2_2752.md.

The other "Not checked" item on joinPacket injectivity is now addressed by worker 17 in R2Packets2752.lean (join_pair_inj on Label × Label, and join_high_bit showing the raw packet ignores bit 128), with the note revised at 56cf52d86 to say heap joins use two 128-bit labels. The revised note also adopts the rowChildCap route as the implemented one, which removes differences 1 and 3 of section 5. I have not audited R2Packets2752.
