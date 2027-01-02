# RL-29. Installed certificate assembly

In Uniform2752Certificate2752 the target is

```lean
theorem images2752_certificate_of_live
    (x : ∀ sk, FreshCut.LiveEstimates (D := certificate_domain sk) sk (treeF sk) (markF sk))
    (reader : ∀ (a : ShrincsGolf.Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (ReaderCharge.Log.ReaderInputs a Q))
    (data : CertificateSources) (pairs : CertificatePairs)
    (offer : LogCap.OwnerWalk.OfferEdge) :
    ShrincsGolf.Certificate images2752 502029
```

Fix sk. Take D to be certificate_domain sk. For every message m the signing
footprint lies in the right summand by the witness m in the finite union.
The tree footprint lies in the left summand. The owner walk obtained by
walk_with_initial offer supplies termination via termination_of_walk with
KeygenTie.keyEvidence before any stage estimates are used.

Take the five segment fields on Sample D from fee0, stepFee, live0 and
nextLive at readyOf sub sk (treeK sk) (markK sk), and kindAt on the same
keyed witnesses. Restrict each field along g ↦ (m,g). Restriction along
any f commutes with segmentLive by induction on i. At zero both values
are live0 (f g). At successor the induction hypothesis identifies the
scrutinees, so both sides stop or use the same nextLive. With live fixed,
a second induction gives the same result for segmentFee. Both branches
have identical previous totals and the live branch adds the same fee.
Thus the restricted segment trace has the fee, live and kind of onTables.
Compute sheetInner only after restriction, on the fixed-message table
space. This gives equality of the entire sheet_trace to onTables without
interchanging the two averaging spaces.

Rewrite setup by function extensionality in m and apply keyed_setup_tables.
For each m transport table_laws from table_inputs_of_live to get skip
and ht2, and transport replay_on_tables for replay. These are precisely
the four signer inputs of certificate_reduced with sheet15Flow. Apply it
to the displayed reader, sources, pairs and same offer. This is conditional.
In particular entry and step gaps, live widths and shared inputs are still
required on the specified D.
