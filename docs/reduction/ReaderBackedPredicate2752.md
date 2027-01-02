# Restrict both catalog witnesses to a production predicate

W21.143 parameterizes the reached catalog at 4103c9144. Use

~~~lean
abbrev ReceiptRule := Trial Empty → Message → Signature size → Receipt → Prop
def anyReceipt : ReceiptRule := fun _ _ _ _ => True
def paidReceipt : ReceiptRule := fun _ _ _ l => PaidKept l.x
~~~

The rule is fixed before the table is chosen. For backedBy retain
the same reached origin, issued key, At, Traced and Matches as before
and add rule v n y r at the witness. Build reachedTableBy by choosing
only among these rows under the same guard. reachedHitBy obtains
all the fields, including the rule, by the choice specification.
For lookupBy, l.entry witnesses the existential using the actual
producer's proof of rule w m z l. No rule is inferred from a row
equality. In ReachedComparisonsBy retain both Traced and both rule
proofs before Shared. Reached.catalogBy uses the rule proof returned
by the producer on the left, and the proof from reachedHitBy on
the right. The CatalogProof callback receives traces and Shared.
Apply the comparison with these traces and the two retained rule
proofs. This is the only point where the two proofs are forgotten.

Use the same rule on the SignedRow member table and its consumer.
Updating only the catalog leaves issuedSource unchanged. Instantiate
the old API with anyReceipt and supply True.intro on both sides.
This preserves the original trace producer and does not require an
arbitrary At witness to have a kept bank.

For paidReceipt, combine the existing matched choices and the
remaining physical observations except bank and selected with the
64 actual SelectedMarks. Apply At.allSelected at those two reached
payments using both PaidKept proofs, hb and pack. These supply the
two missing observations. The existing direct reads and callbacks
argument then gives ReachedComparisonsBy and catalogBy for that
particular table. The producer must still supply a receipt with
PaidKept. An everywhere-false rule gives an empty table, but cannot
meet this producer at a reached output.
