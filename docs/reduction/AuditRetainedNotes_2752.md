# Audit of four Retained notes (worker 17)

Sources only. Notes and Lean read at the tip 1ec00bbffa of bramcohen/astra-w17-retained-join: SignLogRetained2752.md, SignLogRetainedTop2752.md, SignLogRetainedHead2752.md, SignLogRetainedDraw2752.md, with the Lean files of the same names. Statements and the structures named below were read, not proof bodies. No build was run. No sorry, axiom, admit or native_decide text in src/SignLogRetained*.lean.

## 0. Verdict

All four notes match their Lean statements. No mismatch found. Each note ends by naming what it does not supply, and the Lean agrees: none of the four constructs Joined, and the links they leave open are hypotheses of the final lemmas.

## 1. SignLogRetained2752.md

- Paid.n_eq (24), Paid.salt_eq (28), Paid.reply_eq (32): x.n = remFuel x.i, the salt at x.n is x.r, and the message reply at that salt is x.a. MATCHES step 1.
- Paid.acceptedAt (41): an Accepted a with x.a = a.val, place x.p, second projection equal to the mark of x.roots at the first projection, and profileIndex a = profile x.p. MATCHES step 2.
- structure Retained (62): fields a, digest, place, mark, idx, reply, pr : Prior x.p d i, o : Opp, call2 = w, ring = z, source (for every earlier Source), offer at profileIndex a, row x.rowIndex and the salt at x.n, and unique (every Tail equals o.fields). MATCHES "keeps an accepted digest A, a Prior x.p d i, and a single Opp o" and step 3.
- Front.retained (79): hypotheses Front, Launch, nextReady at ht0, Held, Roots, OfferReads, Done at the callback and x10 = 1; conclusion Nonempty (Retained x d w z s i). MATCHES the first paragraph exactly.
- No tally limit appears in the statement. MATCHES the last paragraph.

## 2. SignLogRetainedTop2752.md

- Paid.rootLow (31) and Paid.rootSides (50): the two roots agree modulo 2^19 and both sides are InMerkle. rootWidth (59): truncation to 128 bits loses nothing under InMerkle. MATCHES the first bullet.
- topRepeat (62): the repeat count at the top is 7 for fourth coordinate below 312 and 6 otherwise. topParity (71): the verifier direction is even exactly when the coordinate is below 256. MATCHES the second bullet. Recomputed: (512+r) div 256 is 2 for r < 256 and 3 for 256 ≤ r < 312; (100+r) div 128 is 3 for 312 ≤ r < 412; on the verifier side r shifted by 8 and r−156 shifted by 7 give the same parities.
- Retained.order (87), Retained.token (97), Retained.terminal (104). terminal concludes, for v the across root truncated: v < 131·2^120; wire.top = v div 2^19 div (5·75723); the mark is v div 2^19 div 5 mod 75723; e and v agree modulo 2^19; and the Pk.root evaluation on the ordered pair equals the packet key. Its hypotheses include RootWordsAt x.roots x.old and e = x.along truncated. MATCHES the last two bullets and "the independent inputs": RootWordsAt is the preserved four words, and endAt is the final path endpoint, both taken as hypotheses.
- The token example: with token v div 2^19 div 5 mod 75723 and quotient v div 2^19 div (5·75723), the nodes 0 and 2^19·5·75723 = 198503301120 have token 0 and quotients 0 and 1. Correct.

## 3. SignLogRetainedHead2752.md

- UpperStages (33): three StageReturn fields in order ht2, ht1, ht0 and three Picked fields. Front.headPrior (42): one prior at z with call2 = w, ring = z, HeadTrail, HeadTrail.Inputs, UpperStages and LowerSiblings at every layer. MATCHES "one prior for both the head and the path".
- KeptHead (75): stages; nonce (wire.leafNonce l equals the nonce at l); quotient (wire.leaf l = labels pr l / newCT l); bound (labels pr l < LayerCheck.radix l); target (the word at 0x18f0 of targetState is labels pr l mod newCT l). MATCHES the three displayed lines; the target field is the one the Draw note uses.
- Retained.nonceInput (83) and labelInput (88) read indices 134+l and 140+l. Front.keptHead (93) has the same hypotheses as Front.retained and concludes ∃ r, KeptHead r. MATCHES.
- KeptHead.win (140): from decode, coverage, carry = labels mod newCT and Columns, concludes Win with the node of tipPacket. No verifier screen hypothesis. MATCHES the last paragraph.
- Divisors: newCT l is (data l).carries (Uniform2752ScreenCensus 41) and 54398 appears there for layer 0 (line 27). I did not read the other three values or the label widths from the tables.

## 4. SignLogRetainedDraw2752.md

- KeptHead.residue (36), Front.drawAddress (42: CallbackAddress s r.a 0), KeptHead.ownerTarget (54: the target word at s is labels pr 0 mod newCT 0).
- DrawRead (63): decoded, covered, carry. KeptHead.ownerDraw (69): existence of a DrawRead at layer 0 for callbackPair s. MATCHES the third paragraph.
- KeptHead.upperDraw (75): for an upper tree, takes CallbackAddress, equality of the target word with that of targetState, Completed and Back with 1, and gives a DrawRead at callbackPair v. MATCHES "its inputs are the selected callback transition and the two address and one target reads".
- In all of these the pair is callbackPair of the callback state. No statement equates it with the ordered pair of nodes on the path. MATCHES "the missing link to a path handoff".
- The packet word layout paragraph (tag 4+256·l, shifts 9, 19, 28, 37) was not checked against DrawEntry.request.

## 5. Use

A search of src on the tip for uses of Front.keptHead, KeptHead.win, KeptHead.ownerDraw, KeptHead.upperDraw and Retained.terminal outside their defining statements returned nothing relevant in the SignLog files. On other branches Front.keptHead is consumed by worker 21's ReaderFieldsRetained2752 (see AuditR9aFields_2752.md).

## Not checked

- Build, axiom report, time and memory.
- Every proof body.
- Front, Launch, Held, Roots, OfferReads, Done, nextReady, Prior, HeadTrail, Columns, Win, Joined and CapIssue.selected_of_joined.
- The other Retained notes on the branch (Calls, Edges, Join, Last, Order, Pair, Root, Slots, and the four non-SignLog ones), which primary did not list.
