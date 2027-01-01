# A single receipt interface for the nonce population

Work in the Installed namespace of Uniform2752NonceReturnSupplier.
The split between two descriptions of a successful visit is dispensable.
For the shared variables of ReturnChoice.Source the following holds.

```lean
theorem shots_iff_transfer : s.ShotTransfer D ↔ s.Transfers D
```

The forward direction is transfersOfShots. For the converse take the two
fitted trials w,v, both outputs and retention proofs, the receipt l at v
with proof pos, the first trials fx,fy at v,w respectively and a shot L
of the former. Use pos.picks at the common pair. In normalizedShot for
fx use the top equality of v and salt l.x.r. Its forward implication on
the witness L gives the successful visit at v. Apply Transfers with
exactly these trials, outputs and receipt. Now normalizedShot for fy
with w's top equality and the same pick and salt gives the required
existential by its reverse implication. There is no equality assumption
on the two readings. No application needs this converse as an input.

Use ShotTransfer alone with HeadAgreement in the exported supplier.
Keep both old APIs for compatibility. Add the following short bridge in
SignedRow using the variables of ReturnPrior through Q.

```lean
theorem agreementOfShots
    (h : ∀ t, let s := returnSource rows rules hb Q t
              s.ShotTransfer D ∧ s.HeadAgreement D) :
    ReturnAgreement rows rules hb Q
```

For each t apply ReturnChoice.Source.returnsOfShots to the projections
of h t. This is precisely the pair needed by returnPrior. At D equal
to domain a Q and hb equal to bank a Q, selectedPopulation therefore
takes the same room, trace and representation evidence. Both per-member
proofs remain obligations. No implication from successful visits alone
to byte equality is used. The converse above is for audit only.

## Transcription and cost

Use the nonce branch at 90e738c01. Keep Choice. Put Pack, Blocked and
Winner in Pack, sharing the Nonce header. Put Relation, Prior, Population,
Picks, Salts, Receipt, Fields, Bytes, Single, Transfer, Shot and Supplier
in Relation in this order, lifting the union of outside imports to the top.
Use the Installed header once. Keep local opens and variables scoped by
the inner namespaces, including the SignedRow blocks. The nine blocks
starting at Picks share the ReturnChoice.Source variables through z.
Share this prefix and the later nested opens where identical. Leave
one-line forwarding imports at the old paths. Preserve all declarations
and axiom reports, add the bridge and its report. Check the supplier
and downstream allowance. No new global options.

Sixteen files total 73407 raw bytes against 57376 allocated. Repeating
only the outside namespaces, opens, options and final two ends costs
26046 bytes beyond the first header in each group (1615 twice, 1989,
1990, 2093 nine times). This gives 47361 before forwarders, the bridge,
extra queries, local header sharing and import deduplication. Even with
2000 bytes of additions the estimate beats allocation by 8015 bytes.
This replaces the corresponding shared-header estimate if selected.
No incremental μG or time credit.
