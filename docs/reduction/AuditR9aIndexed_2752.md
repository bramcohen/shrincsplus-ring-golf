# Audit of R9aIndexed2752.md (worker 17)

Sources only. Note read at 7097f47850 on bramcohen/astra-w17-r9a-owner. Lean read at the branch tip f904999825 (R9aWitness2752.lean and R9aIndexed2752.lean, added in the tip commit). No build was run. Neither file contains sorry, axiom, admit or native_decide text.

## 0. Verdict

Both points primary asked about hold. planOfIndexed has the original failed field by definition. The transfer premise is an instance of the quantifier shape the paired traversal uses (two digests picked at the same place, any two salts), so it is not stronger than that. It is not yet proved: no theorem on the branch concludes owner presence for the second ticket, and Indexed has no instance.

## 1. The interface

R9aWitness2752.lean:

- Witness sk m mark h p t: pick mark t.2 = some p and the visit at ticket t and place p evaluates under h to success.
- structure Indexed sk m mark h retained word salt active, two fields.
  - witness: every retained v has some ticket t with Witness at v. One successful picked visit per live place. MATCHES.
  - transfer: for every active i, every retained v with pick mark (word i) = some v, and every ticket t with Witness at v, if r0 of (S sk m t.1 t.2) at h, v is present then r0 of (S sk m (salt i) (word i)) at h, v is present. MATCHES "transfer of owner presence from such a witness to (salt i, word i) only when pick mark (word i) = some v".
- Indexed.tested: under those hypotheses the tested ticket is itself a Witness at p. The proof takes the upper flags from the witness's success and reuses them at the tested ticket (Passed is used at a different ticket by a type ascription, so it relies on the upper stages being definitionally ticket independent), then applies transfer. MATCHES the note's second paragraph.
- Indexed.chooseAt: the function τ is the tested ticket at p, the chosen witness at other retained places, and the tested ticket elsewhere. MATCHES. At p it needs a witness only when p is retained, through tested.

## 2. Local replay and planOfIndexed

R9aIndexed2752.lean:

- localModel sk m τ keeps the three tree stages of model sk m and replaces the owner by the original owner at ticket τ v, ignoring the incoming salt and digest. MATCHES.
- localReplay: ReplayFacts from the Regions of the original. localOwner: Owner for the local program, by the identity on the presence hypothesis. This is the note's "by reflexivity"; it type-checks only if r0 of the local program is definitionally independent of the ticket, which the definition of localModel suggests. Not built here.
- localVisit: the local visit at any ticket equals the original visit at ticket τ p, by rfl.
- Indexed.excludes: for an active i picked at p with a failed original visit, runs Replay.plan on the local program for this one index. positive comes from the witnesses through localVisit. The failed witness is converted by localVisit and τ p = (salt i, word i). The local program is then discarded. MATCHES.
- planOfIndexed takes Indexed with the constant true predicate. Its fields are mark, word, retained passed through, and
  failed i f := ∃ p, pick mark (word i) = some p ∧ evalWithAnswerFn h (visit sk m (salt i) (word i) p) = Sum.inl f,
  with visit the original Scan.TargetStages.visit. This is the same expression as in planOfPicked and as the failed field of Replay.plan at the original visit. planOfIndexed_failed is Iff.rfl. MATCHES "the original failed field by definition, including all indices and both the original word and salt".
- planOn is the variant with active i conjoined into failed. MATCHES the note's index predicate remark.

No fallback digest, repair or PickedOrders is used. R9aIndexed2752 imports R9aWitness2752, which imports R9aOwner2752, but uses none of repair, paidModel or PickedOrders.

## 3. Is the transfer premise stronger than the paired traversal

Shape of the paired statements on the tip:

- R9aSeeks2752.offerBase (33), fromStartup (48), fromReturned (63): for arbitrary salts sa, sb and digests a, b with pick mark a = some p and pick mark b = some p. fromReturned works at mask p h with the launch state at h and the carry ((S sk m sa a).r1 h p).2.2, and needs the root and LogCap.BootProof.Returned, which do not depend on the tickets.
- R9aInventory2752.commonSeek (65) and R9aMetadata2752.toClear (87) continue from two primed states at the same place.

The transfer field instantiates this with a = t.2, sa = t.1 (the witness) and b = word i, sb = salt i. Both digests are picked at v: the witness by its first component, the tested one by the hypothesis pick mark (word i) = some v. Salts are unrestricted on both sides. So the premise asks for nothing outside "every picked ticket, any salt". It is in fact narrower in three ways: the source must be a successful picked visit, v must be retained, and only one direction is asked.

Two things the premise needs that are not ticket quantifiers:

- It is stated for r0 evaluated at the installed hash h, while the paired traversal runs under mask p h. R9aOwner2752.md says the isolated owner evaluates on mask p h, and WinningOrder.present makes that link for a single ticket. I located no statement linking r0 at h for two tickets.
- fromReturned needs the root and boot facts. Indexed does not carry them, so a proof of transfer has to supply them from elsewhere.

Status: no theorem on the tip concludes the presence implication for a second ticket, and a search of src found Indexed, Witness, planOfIndexed and planOn only in these two files. The note says the traversal induction is a separate obligation. MATCHES.

## 4. Prose only

The veto example in the first paragraph (a vetoed hit followed by an accepted hit violates the no-veto clause of ReadyOrder for the two-element list) has no Lean statement. I did not check it against the definition of ReadyOrder.

## Not checked

- Build, axiom report, time and memory. In particular the three definitional steps (localOwner, localVisit, the Passed ascription in Indexed.tested) are plausible from the definitions but unbuilt.
- ReadyOrder, OwnerStartup.primed, legal_owner, R9aRanges2752 and R9aMenu2752, cited in the "Machine quantifier" section.
- The bodies of the paired traversal files (R9aSeeks, R9aStart, R9aInventory, R9aMetadata, R9aDeep*, R9aCounts, R9aContext).
