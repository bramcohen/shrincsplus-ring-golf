# Audit of R9aOwner2752.md (worker 17)

Sources only. Note read at 4dd15b03b6 on bramcohen/astra-w17-r9a-owner. Lean read at the branch tip 66fc106126. No build was run. A text scan of src/R9a*.lean, ReaderWriterReplay2752.lean and SignAddressStages2752.lean found no sorry, axiom, admit or native_decide.

## 0. Verdict

Both points primary asked about hold. The countermodel is valid against the structures as they are stated in Lean, and it is not itself formalised. planOfPicked keeps the original failed predicate by definition, and planOfPicked_failed is Iff.rfl. The exclusion now rests on one hypothesis, PickedOrders, which has no constructor on the branch.

## 1. The countermodel

Claim: ReplayFacts and positive do not imply Owner (and so do not give Plan.excludes).

Checked against SignRowsReplay2752.ReplayFacts (180 to 206: compose, ok3, ok2, ok1, carry3, carry2, loc3, loc2, loc1, noMsgC, noMsgR), SignAddressStages2752 (AddressStages, S, visit, Regions 57, replay 67) and ReaderWriterReplay2752 (Passed, Owner, plan).

Take an AddressStages whose ht2, ht1, ht0 are pure with flag true and a constant carry, and whose owner is pure, returning some () exactly when the digest argument is zero. Take C and R empty.

- Regions holds: a pure computation is Within any set, and noMsgC, noMsgR are vacuous on empty sets. AddressStages.replay then gives ReplayFacts. No field of ReplayFacts mentions s0 or r0, which is the note's "ReplayFacts makes no s0 comparison". MATCHES.
- positive holds at every place, with digest zero.
- Owner fails at any retained place: both tickets pass, r0 is some at digest zero and none at digest one.
- The conclusion fails too, so this is not only a gap in the route. With word i picked at a retained p and a nonzero digest, failed i owner holds, addrEq owner p p holds, and retained p = true.

So Owner is a real extra hypothesis of Replay.plan, as the note says. I found no Lean statement of the countermodel; it is prose only. It is a model of the abstract interface, not of the signer, and the note says so.

Arithmetic: (2^50 − 1) div (39·135·255^3) = 12896, with 39·135·255^3 = 87300939375. MATCHES. I did not check that 12896 fails good.

## 2. The paid-domain repair

R9aRepair2752.lean:

- picked_at: for every mark and place there is a digest picked at that place. The packet is ⟨p, 0, ⟨0, bound⟩, (0,0), 0, 0⟩, pulled back by layout.symm with its own mark, and layout.apply_symm_apply closes it. The bound is 0 < rawMass p, by cases on multiplicity, whose values are 745, 820, 828 (Alias29Map 10). MATCHES the note.
- repair mark a p is a when pick mark a = some p and the chosen fallback otherwise. repair_picks: pick mark (repair mark a p) = some p.
- paidModel replaces only the owner field of model sk m, by owner r (repair mark b v) v. The salt is kept. MATCHES.
- paid_replay: ReplayFacts for paidModel, from the Regions of the original (top, middle, bottom, noMsgC, noMsgR), which mention only the upper stages. MATCHES "its Regions proof is unchanged".
- paid_visit: under pick mark a = some p the paidModel visit equals the original visit. Proved by if_pos and unfolding.

## 3. planOfPicked and Plan.failed

R9aOwner2752.lean:

- planOfPicked rows word salt is a Plan whose failed field is written out as
  ∃ p, pick mark (word i) = some p ∧ evalWithAnswerFn h (visit sk m (salt i) (word i) p) = Sum.inl f,
  with visit the original Scan.TargetStages.visit (opened at the top of the file), not the paidModel visit. mark, word and retained are passed through unchanged.
- This is the same expression as the failed field that Replay.plan (ReaderWriterReplay2752) produces when its visit is the original one. planOfPicked_failed states the equivalence and its proof is Iff.rfl. MATCHES "definitionally".
- excludes_of_picked supplies the excludes field. It runs Replay.plan on paidModel with rows.owner and rows.positive, and converts the original failed witness to a paidModel one by paid_visit at the picked place. The existential in failed carries its own pick witness, so the rewrite is always at a paid place. No statement is made about an unpaid digest. MATCHES.
- The domain D comes from Scan.TargetStages.enlarge ∅, as the note says.

## 4. What remains a hypothesis

R9aOrders2752.lean:

- WinningOrder sk m h p sa a is the note's record: a carry c and list xs with ReadyOrder (mask p h) c (response p (mask p h)) xs (ownerStart ... ((S sk m sa a).r1 h p).2.2) and lost ... xs 14 = false.
- WinningOrder.present (r0 is some ()), by prepared_loss with reference h, as the note says. owner_of_orders, WinningOrder.successful, positive_of_picked, PickedOrders.owner, PickedOrders.positive are proved.
- structure PickedOrders has two fields: upper (Passed (S sk m 0 0) h v for retained v) and orders (a WinningOrder at every retained v for every salt and every digest picked at v).
- A search of src on the tip found PickedOrders, WinningOrder and planOfPicked used only in R9aOrders2752 and R9aOwner2752. No instance is constructed. This is the note's "missing machine input". The later commits on the branch (R9aDeep*, R9aSeeks, R9aInventory, R9aStart, R9aMetadata) appear to work toward it; I did not audit them.

Note that orders asks for a win at every picked digest and every salt, not only at the tickets the signer actually pays. That is stronger than the note's "for each ticket in scope", and it is what PickedOrders.owner needs, since repair may substitute the fallback digest.

## Not checked

- Build, axiom report, time and memory.
- The claim that upper stages of the actual T.S are definitionally independent of salt and digest was checked only at AddressStages.S (s3, s2, s1 do not mention sa or a); the r3, r2, r1 unfolding and WinningOrder.successful's use of it (Passed at ticket 0 0 used at ticket sa a) were read, not rebuilt.
- Digest.Choice, good, and the statement about A5r's OwnerRows and legal_owner.
- prepared_loss, ReadyOrder and localFailure bodies.
- The six later R9a notes and their Lean on the branch.
