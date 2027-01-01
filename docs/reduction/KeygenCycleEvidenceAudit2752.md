# Audit of installed keygen termination and evidence

The pinned declarations of CERT.8.1 and CERT.8.2.1 are in
`Alias29.U2752.KeygenTie`. Their file, `src/Top2752KeygenTieFull.lean`,
has blob `6980df18cec92b076bce190d59f0e66c397c23cd` at both checklist
revisions (`392d492523` and `2a821cebe9`) and at the integration base.

## CERT.8.1

The cycle bound follows from the installed machine path once the adapter
below elaborates. The
named declaration `total_2752` projects the output conclusion of that
proof and its type is

    ∀ (h : Hash) (sk : SecretKey),
      ∃ pk, (evalWithAnswerFn h (images2752.run .keygen sk)).output = some pk

For strict cycles, use the fifth conjunct of `Keygen.Local.run`.
`path_of_tie_at` specializes the local path to the budget of `tie sk`.
For every hash, the run has cycles at most this budget bound. `tie_fits`
gives the strict comparison with `CYCLE_LIMIT`. The two inequalities
compose. A statement that directly matches the leaf is the following,
in the same namespace and with the same opens as `total_2752`.

```lean
theorem keygen_cycles_2752 (h : Hash) (sk : SecretKey) :
    (evalWithAnswerFn h (images2752.run .keygen sk)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt
    (((path_of_tie_at (tie sk) rfl (tie_hm sk)).run (tie_fits sk) h).2.2.2.2)
    (tie_fits sk)

#print axioms keygen_cycles_2752
```

The arithmetic ceiling following from `retry_numbers` is

    130 * (380723 + 59570 + 1000000 + 3)
      + 12 + 37602250 + 4 * 2027799506 + 4 * 14000000000 + 104 + 1
      = 64336038871 < 68719476736.

The ceiling includes the three final calls and the halt. The proposed
alias has no proof premises. The checklist's current declaration name
has a type mismatch with the cycle statement.

## CERT.8.2.1

`keyEvidence : KeyEvidence images2752 Keygen.RootPackets.Pair` is a
closed definition in the pinned source. `keyEvidenceOfTie` uses
`budgetOf (tie 0)` as the common budget. `budgetOf` reads fields whose
values in `tie` are independent of the secret key, so the common-budget
equation is reflexive. The evidence installs `path_of_tie_at` for each
key and the strict budget fit from `tie_fits 0`. Its table is the
footprint of the lifted plan tree and the coverage inclusion is reflexive.
`Keygen.Local.budget_iff` applied to the moment bound supplies the
finite-table cost field. The declaration type matches the named leaf. The pinned proof has a
build blocker in the adapter that supplies its local path.

## Installed submission adapter

The recorded `integ0101a` build reports a type mismatch in
`Top2752KeygenEvidence.path_of_tie_at` at `exact path_of_tie T hm`.
The adapter has the same source blob
`95d94e420bdacf5bd8d172817a53e6141ba83c2e` at the build revision and
at the integration base. The local path is indexed by the submission.
`path_of_tie` constructs a path for a submission with `Signer.image`,
and `images2752` uses `SignerLog.image`. The distinct submission
indices prevent direct use of the legacy path.

The existing `TopCall.keygen_local` takes any signing image `sg`. The
body supplied in `path_of_tie` works at that image because the
invocation uses the keygen initial state. `submission` fixes the sizes
and layout and selects `Keygen.Image2752.image` at `.keygen`.
`initialState` reads only those fields at that program. Consequently
the two initial-state expressions in the invocation are definitionally
equal for any `sg`, so `T.leaves u t inv lv` works with the new binder.
All subsequent step and segment proofs use `Keygen.Image2752.image`.

Extract the existing body into `path_of_tie_for` with this statement.
Keep `path_of_tie` as its specialization to `Signer.image`.

```lean
theorem path_of_tie_for (sg : Image) (T : Tie sk)
    (hm : T.mL + (T.mP + (T.mK + T.mR)) ≤
      130 * (T.BL + T.BP + T.BR) + (T.XL + T.XP + T.XR + T.XK)) :
    Keygen.Local (submission Keygen.Image2752.image sg Verifier.image)
      (budgetOf T) plan sk
```

Use `TopCall.keygen_local sg Verifier.image` in the extracted proof and
`path_of_tie_for SignerLog.image T hm` after `subst same` in the adapter.
This keeps the existing legacy theorem and its clients available and
specializes the shared proof directly at the installed submission.

The pinned sources already print axioms for the key adapter and the
evidence. The repair needs those reports plus `path_of_tie_for` and
`keygen_cycles_2752`. The recorded failure leaves CERT.8.2.1 blocked
and the proposed CERT.8.1 alias requires the same repair.
