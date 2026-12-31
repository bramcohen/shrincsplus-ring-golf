# Audit of the traced receipt refinement

Reviewed W22 NonceLowerReceipt2752 at ac346cb6c3aa1cae1b42e17dcf57bd1391905f32.
The producer refinement passes on paper. This is a construction
of a particular receipt for an issued signature. It does not
justify a universal Traced claim about arbitrary Receipt values.

* In R9aPaymentHandoff.Search.pass, stage is built with first t
  and last v. The existing proof uses that same stage twice.
  To preserve the identity after projection, keep the new first
  equation inside the existential together with StageReturn and
  Picked. For clarity the refined continuation can return
  HandedAt together with the refined handedStep. At the producer
  duplicate the local witness stage, then erase the extra conjunct
  for HandedAt.step. Extract all later bounds and Picked from
  the refined witness. No matching of independent existentials
  follows from HandedAt.physical.
* priorTo expands to s = w, a single handedStep, and two
  consecutive handedSteps. Consequently the three concrete search
  entries use w, z2, z1 respectively. Keep the tree endpoints
  distinct from these entry states. Chain.mid and Chain.low take
  the erased HandedAt proofs, leaving the actual first equations
  for the receipt. At ht0 the final handedStep prefix and f.pre
  have the same start, hash, stop and length. Residual zero
  hence identifies the two ring states without requiring
  uniqueness of nextReady.
* The proposed AtPair is exactly the tail of AtSelection following
  nextReady in R9aPaymentFinish. receiptBudget stores its predicate
  at the split callback v and left endpoint u. Prepending changes
  the prefix to v only. Hence fixing the initial a,b through the
  owner induction does not constrain the moving callback states.
  Reattach the chosen front after the induction.
* Use the construction **inside** Front.headPrior and Front.keptHead.
  Their public existential outputs do not identify a chosen prior.
  In SignPathStages.Prior.move the stage values remain unchanged.
  Reduce first by cases on the three layers after the three moves.
  This identifies each endpoint of Traced using its own retained
  first equation. The final buffer argument in receiptOf still
  uses the same winning payment, entry arrival and offer endpoint.
  Carrying the extra witness through Winner does not change salt
  or message indexing.

This supplies the actual Search inputs of AuditReaderLower2752
for a pair of receipts chosen by tracedOf. The comparison still
requires the separate common heap and eligible input hypotheses.
