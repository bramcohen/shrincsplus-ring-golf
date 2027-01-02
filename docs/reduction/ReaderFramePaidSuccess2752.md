# The paid success test at a retained reader place

The census set used in [ReaderFrameKeep2752](ReaderFrameKeep2752.md)
can be expressed directly in the vocabulary of the paid proof. For
arbitrary calls `C`, a table `x`, and a place `p), set
`f := LogRows.decisions hb C x`. Then the exact contract is

```lean
theorem mem_keep_decisions_iff (x : D → Ans) (p : P) :
    p ∈ Census.keep (decisions hb C x).leaf (decisions hb C x).branch
      (decisions hb C x).suffix (decisions hb C x).top ↔
    clearAt hb C p x ∧
      C.ownerExitOne p (ownerCarry hb C p x)
        (fun j => x ((layoutDeep D).leaf.block p j))
```

The top, suffix and branch membership lemmas turn the absence of
upper failures into `clearAt`. The leaf membership lemma says
that the leaf fails exactly when `clearAt` holds and the owner
fails. Write `U` for `clearAt` and `E` for owner success. With
the definitions of `Uo₀` and `OwnerRow.W`, owner failure is
`¬ (p = p ∧ E)`, hence `¬ E`. The census membership is therefore
equivalent to `U ∧ ¬(U ∧ ¬ E)`, which is equivalent to
`U ∧ E`. In particular, an upper failure can make the leaf failure
test false even when the owner fails. Absence of the leaf failure
alone is insufficient.

On the actual snapshot, use the same table `shift a Q x.1
u.posteriorOrdinary` as `rowDecisions`, and `C := paidBase (bank a Q)
input`. The existing live-frame equivalence now compares
`Source.Wins` against upper clearance and the actual isolated
owner first exit at the carried value on that shifted table.

This states the physical obligation in terms of the actual owner
entry. On the census side, the owner entry is the focused model
with `Owner.extend p (focus E p v)` and `focusedEntry input p
carry`. On the reached side, `Reached.producePaid` extracts a
receipt, trace, retained paid call, and ordinary rows from a
successful physical signing run. To infer census membership from
that receipt, a proof must align the receipt's paid launch and
ordinary rows with the specific shifted table and carried value.
Conversely, first exit on the focused model by itself does not
construct a successful signing run from the gated table.
