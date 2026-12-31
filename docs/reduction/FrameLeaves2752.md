# Keep the frame counts and tape types independent of the signer proof

In the existing Calls.Hypertree and Calls.Fixed namespaces of
Uniform2754CallsHypertree and Uniform2754CallsRenew, retain exactly

```lean
abbrev TopTable := Orc Node Ans (tr (Alias29.SearchCost.index 3))
abbrev Tape (i : ℕ) := Space (tr i)
abbrev Forest := (S1 X → Hypertree.Tape 0) × (S2 X → Hypertree.Tape 1) ×
  (S3 → Hypertree.Tape 2)
```

Move these to CallsTapeTypes, importing Alias29Concrete and
Uniform2754DrawLayout. The assign equivalence on the top and the three
parse equivalences in ImagesTapes.unpack have exactly these codomains.
The pair construction is unchanged. Hence decode, sample and readTapes
keep their previous types by reduction. In particular neither a retry
policy nor its moment estimate is necessary for these equivalences.
Import the new leaf in ImagesTapes instead of CallsRenew. Import it in
CallsHypertree to preserve all names in the old signer chain.

In Calls.Digest with the original opens of Uniform2754CallsCensus retain

```lean
inductive Mode where
  | skip
  | fresh (w : Width)
  | old
  deriving DecidableEq

theorem width_mass (w : Width) :
    mass (fun s => width s = w) = npos (Retry.widthIndex w) * numer (Retry.widthIndex w)
```

Move Mode and the original proof to CallsFrameModes with CallsWidth,
FailureStage and CallsDraw. For width_mass restrict raw multiplicity
to the chosen tier, zero elsewhere. Summing the two independent
512-entry dimensions first gives the factor 512 squared. The remaining
rectangle sum has 412 by 992 entries. Use rectangle_sum and reduce
the three width cases as before. DigestStep uses this equality through
mass_eq. Its acceptance, skipping, reuse and plan proofs remain its own.
It uses neither the old plan law nor the stateful signer payment.
Have CallsCensus and DigestStep both import the new leaf. The old
CallsCensus still exposes its full API. No change to a price or μG.

## Joint reach

Run `python3 -I -B docs/reduction/scripts/FrameLeaves2752.py DIR REPORT`
on the RoleComparison inputs of MaskCore. The five lines have SHA256
`294a2cf4681c6f6bab5b45e67f3c59c0a01bc78c17c04669cc4e5e3319514228`.
The original 200 roots stay fixed. Replace edges by the imports of
the new leaves to count the gross effect. The tape cut alone disconnects
3 modules at 19583 bytes. The two together disconnect 81 at 119954
including 6684 machine and 113270 reduction. The latter figure includes
the first cut. Subtract both new leaves and the client changes. Preserve
the old routes for compatibility checks and claim nothing for any
module independently required by the final linked roots. No CPU credit.
