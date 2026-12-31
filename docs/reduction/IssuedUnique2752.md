# Exactly when one fixed catalog returns the issued bytes

At 17ecd2385 use the namespace and opens of Uniform2752NonceReachedCatalog.
Fix the source, domain and rule before comparing two uses of the
same key. Keep the activity, terminal and trace inside each witness.

```lean
variable {V : Type} {s : Source V} {D : Finset Query} {rule : ReceiptRule}
    {q : TicketRow.Key} {z y : Signature size}

def IssuedAtKey (s : Source V) (D : Finset Query) (rule : ReceiptRule)
    (q : TicketRow.Key) (z : Signature size) : Prop :=
  ∃ (w : Trial Empty) m (l : Receipt), s.Reached D w m z ∧
    q = issuedKey w m z ∧ l.At s w m q z ∧ Traced l ∧ rule w m z l

theorem equalPacked {tab : TicketRow.Table}
    (a : (tab q).bind (fun row => row.pack q) = some z)
    (b : (tab q).bind (fun row => row.pack q) = some y) : z = y

theorem issuedUniqueIff :
    (∀ q z y, s.IssuedAtKey D rule q z → s.IssuedAtKey D rule q y → z = y) ↔
    (∀ q z, s.IssuedAtKey D rule q z →
      (s.reachedTableBy D rule q).bind (fun row => row.pack q) = some z)

theorem Reached.packUnique (cmp : s.ReachedComparisonsBy D rule)
    (a : s.IssuedAtKey D rule q z) :
    (s.reachedTableBy D rule q).bind (fun row => row.pack q) = some z
```

For equalPacked reverse a, compose with b and use injectivity of
some. This proves the reverse implication of issuedUniqueIff by
specializing both packs at the same table and key.

For the forward direction unpack the witness for z. Rewrite the
key by its equality to the actual issued key. The trace, rule and
At proof give a lookup by Reached.lookupBy. Take any row returned.
By reachedHitBy it has a backing witness with its own trial, message,
output y and receipt. Forget only Matches to obtain IssuedAtKey
for y. Apply uniqueness at this key. Now project the backing
Matches against its own At proof and the lookup, then transport
the output to z. No equality between the receipts, table rows,
physical histories or existential orders is needed.

For packUnique use the forward direction. Given two witnesses,
Receipt.At.sameOutput needs only fields for the shared pair.
Apply cmp to their actual reaches, key equations, At proofs, traces,
rule witnesses and shared projection. Project fields from the result.

This proves §9.4.4 and an alternative payload criterion for §8.2.5.4.
The rule must still admit an actual traced receipt at each required
call. An always-false rule makes both sides of the equivalence
vacuous and supplies no service. Keep the separate opening equation,
the guard, and the preselected source in [IssuedAdvance](IssuedAdvance2752.md).
The equivalence concerns packed output and does not construct
the stronger CatalogProof from output equality alone.
