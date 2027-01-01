# CERT.2.1 shared keygen budget

The declaration at `9dae67435a` is
`Alias29.U2752.KeygenTie.keygen_tie_and_budget` in
`src/Top2752KeygenTieBudget.lean`. Its statement matches CERT.2.1:

```lean
∃ b : Keygen.Budget, b.bound < CYCLE_LIMIT ∧
  ∀ sk, ∃ T : Tie sk, budgetOf T = b ∧
    T.mL + (T.mP + (T.mK + T.mR)) ≤ 130 * (T.BL + T.BP + T.BR) +
      (T.XL + T.XP + T.XR + T.XK)
```

Use `budgetOf (tie 0)` for the common budget and `tie sk` for each
secret key. The budget uses the fixed entry and root allowances and the
compression and auxiliary cycle allowances from the tie. Those fields
are independent of the key, so the budget equality is reflexive.
`tie_fits 0` gives the strict budget fit and `tie_hm sk` gives the
required step inequality. The theorem is closed and its axiom print
is present.

The installed machine-path consumer is
`Top2752KeygenEvidence.path_of_tie_at`. Commit `32321959e3` changes
that consumer to `path_of_tie_for_signer SignerLog.image`. For the
shared budget, the equality above transports each path to the same
budget. This gives a local keygen path for `images2752` and supplies
the installed evidence's path field.

The module is already registered and present on `bundle-0101e` with
the same source blob as `9dae67435a`. The checklist should point to
`Top2752KeygenTieBudget.keygen_tie_and_budget`. That file imports
`Top2752KeygenTieFull`, which already imports the earlier tie material
through `Top2752KeygenEvidence`. The later module is the appropriate
location for the package. This is a source finding. The relevant VM
probe is `Top2752KeygenTieBudget`.
