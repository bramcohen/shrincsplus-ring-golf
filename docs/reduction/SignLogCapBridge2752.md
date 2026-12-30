# Selected continuation for the cap owner search

Use the CapIssue integration containing selected_result. Define a
predicate at the actual return y with fixed z,h,m,pk,n by

```lean
∃ (a : Accepted) (s : MachineState) (r : Nat)
  (g : Offer s y (profileIndex a) r h (salt z h n)),
  h (msg (salt z h n).val m) = a.val ∧ Producer (a := a) g pk
```

For this predicate S the conclusion is precisely

```lean
∀ y, S y → Arrived y h T →
  Issued.Path h SignerLog.History.im True (HaltResult z h m pk n) y
```

Destructure S, apply Reference.Selected.selected to g, reply and
producer and unpack the witness w. TypedAt and CapIssue.TypedSig are
definitionally equal, including the returned height, path count and
all fields. Feed that proof, low word, high word, zero pad and
verification output to selected_result. The path starts at y so the
extra arrival argument in owner_search is unused.

To introduce S from one physical path take the unique-tail conclusion
of Front.actual and Joined at the signature g.ok.head.attach
(o.fields (profileIndex a)). Its path is definitionally o.fields.
Joined.cuts and producer_of_fields supply the existential producer.
This is a continuation lemma. callback_exits alone supplies only
Done, success and the return PC, so the physical history must still
be retained across resumed seeks.
