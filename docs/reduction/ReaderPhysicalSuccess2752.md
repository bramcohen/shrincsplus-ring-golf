# Success on two paid records

Work in SignerLog.Scan.TargetStages.Retry.A5. Strengthen ModelRun x j by
keeping n + 84845 ≤ CYCLE_LIMIT with the good path of length n. In
ReturnedOffer.pairedHit the jump costs 1, permittedRun costs at most
33688579, and the successful arm of pairedSeeksHit reserves 84845
within the remaining CYCLE_LIMIT - 33688580. Thus the strengthened
conclusion needs no additional premise.

* ModelRun.won (run : ModelRun x j) proves
  `((Payment.stages x).r0 x.h x.p).2 = some ()`.
  Append packed at the typed model return j to the model prefix. Its
  length is at most 84845. Issue.owner_result therefore identifies
  the state in the bounded owner evaluation with the issued endpoint.
  Evaluating the bind in owner gives the stated option.
* ReturnedOffer.visitSuccess (out : ReturnedOffer x v t) proves
  `evalWithAnswerFn x.h (visit x.sk x.m x.r x.a x.p) = Sum.inr ()`.
  Use pairedHit for won, launchVisit and started.result for startup,
  then cut.facts for the three true carry tests of Stages.outcome.
  Conversely paidSplit under TopBank x.old eliminates its failure arm
  by disjointness. Write HasOffer x for ∃ v t, ReturnedOffer x v t.
* successAway (same : ∀ q, Away p q → x.h q = y.h q)
  (ne : p ≠ x.p) (key : x.sk = y.sk) (msg : x.m = y.m)
  (idx : x.i = y.i) (place : x.p = y.p)
  (bx : TopBank x.old) (by' : TopBank y.old) proves HasOffer x ↔ HasOffer y.
  By entryWords the two salt and digest inputs coincide. awayVisit
  covers every branch of the first visit, so eval_eq_of_qall transports
  its result across the change of hash. Apply the preceding equivalence.

For the specialization to index zero let sk,m be fixed, let h,g agree
on Away p, and suppose root scanFull sk returns some pair under h.
The same root is obtained under g by root_common since every such query
has no row. For any a with pick (mark pair) a = some z, p ≠ z, take
firstPaid on each side using W21's firstHash. The two firstHash answers
agree on Away p because seed has no row, hence the two index-zero
addresses coincide. At that address both answers are a, elsewhere the
original equality applies. Thus we get x,y satisfying the firstPaid
conclusions with identical sk,m,z,a, both top banks, agreement of hashes
away from p and HasOffer x ↔ HasOffer y. This works also when both
reject. It does not justify choosing unrelated keys for two histories.
