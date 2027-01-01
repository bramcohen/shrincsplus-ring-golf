# Physical reader audit clarifications

These corrections accompany the first 24 section 2 reviews against
StepCensus2752 at 3982631b05. Stage 4 here means an audited paper
argument under the stated premises. It gives no build, measurement
or promotion of any unreviewed premise.

## Row 2

Read ReaderPhysicalAssembly2752 at bb74e07c2 as a conditional
composition. In particular use the Mixed and Across comparisons
as hypotheses wherever invoked. Their separate rows retain their
own status. These three references are paper lemmas.

* NonceTopAudit2752 at 260269343, eligibleCut, takes Launch on
  both sides, the left RingCut, right Arrived and two Eligible
  witnesses for the same raw table, seed, hash and place. It
  gives a right cut and equality of the indicated ht0 projection.
  Its strengthened simulation postconditions remain required.
* ReaderPhysicalRows2752 at bb74e07c2 states beforeOwner and
  gives the argument for comparing each launch to the same node
  array. Use it twice at each required index.
* ReaderLookupSupport2752 §6 at faec26ebe gives orderOfFirstTransfer.
  At the fixed kept place and actual top pair, firstPaid on the
  picked digest supplies FirstTrial. The transfer must apply to
  every such paid trial and digest. It yields HasOffer, then
  orderAtOffer uses the digest and hash equalities of this trial.
  No equality of arbitrary left and right trial places follows.

Retain the paid launch, attachment, ordinary projections, Fixed,
scheduling and other external inputs of Assembly. The budget
470541 B and 2975.53 s remains a scenario.

## Row 2.1.6.5.3

PublicAt is a paper definition in ReaderPhysicalEligible2752 at
bb74e07c2. It requires DirectGate.Direct Q and Away z Q for each
z distinct from p. Use Uniform2752NonceDirectGate at b037832bd.
For permitted (.leaf p) Q, a row at .leaf z forces .leaf z =
.leaf p by the second conjunct of permitted (SignLogTarget2752:32
at bb74e07c2), hence z=p. This proves the Away fields.

Assume Q.1 = 0. The low-byte 4 case is DirectGate.offer. For
word residue 1280 or 1536 modulo 4096 write w0 Q = 4096t + 256k
where k is 5 or 6. Thus the low byte vanishes and w0 Q ≠ 3.
Physical.word_zero transfers the byte to Q.2.toNat since 256
divides 2^64. For the remaining cls field use the following
declarations at bb74e07c2.

1. SignLogPacketClass2752:62 gives Packets.classify_of using
   Q.1 = 0 and w0 Q ≠ 3.
2. Uniform2752PacketClassifier:67–85 branches on tag zero.
   The special branches return pkMerge, pkRepeat0 or pkRepeat1.
   Otherwise division by 256 followed by reduction modulo 16
   gives k, so the result is bgsOwnerRoot or bgsMerkle.
3. Uniform2752ReaderPlaceLayers:138–144 maps every one of these
   cases to none, since clsK can return some only on wotsChain.

This proves the last classification step. To infer equality of
answers still require the shared member, eligibility or the
applicable DirectGate.read hypotheses of ReaderPhysicalPublic2752.
