# R.13 winner direct specification for the certificate

RL-05 connects the winner-installed reader to
`Uniform2752CertificateReader.certificate_bounds`. The consumer at
`46a80ef2037` takes `CertificateDirectInput`, an abbreviation for
`ConcreteDirectSpec`. At bundle revision `7679990a0`,
`ReaderInstalledSuffixBill2752.remainingReaderHypotheses_of_winner`
already constructs a value of precisely this type inside its body.

Use the argument telescope of `remainingReaderHypotheses_of_winner`
through `hpairL`, with the same implicit indices and the same
population `S`. The new declaration's result type is

```lean
    ConcreteDirectSpec a Q low hi input sel proj (S.winnerSpec f ordered)
```

Use the record already passed to `remainingReaderHypotheses_of_spec`
in the existing theorem. Specifically:

* `h_issued := (S.winnerSpecEvidence f ordered).1`, with the member
  table and back table of `S.winnerSpec f ordered`.
* `h_direct_agree := (S.winnerSpecEvidence f ordered).2`, with the
  same readout and direct signing input.
* `h_rank_ev := S.winnerSpecRanks f ordered`, with the supplied
  `upper_basis` and `h_upper_rows` used in their original fields.
* Pass `famD`, `famM`, `famA` and the fields for `η_ev`,
  `L_ev`, the suffix bill, the machine comparison and the nonterminal
  and pair-event bounds through at the same indices.

The typing follows from the existing record literal and the indexed
result of `remainingReaderHypotheses_of_spec`. There is one winner
population throughout. In particular neither the signing input nor the
tag projection is chosen again downstream.

Define `concreteDirectSpec_of_winner` with this record as its result.
Keep `remainingReaderHypotheses_of_winner` as the composition with
`remainingReaderHypotheses_of_spec`. Then a caller can apply
`certificate_bounds` to `concreteDirectSpec_of_winner ...` by
definitional equality of `CertificateDirectInput` and `ConcreteDirectSpec`.
The same spec is also suitable for the certificate's transfer adapter.

This exposes the already supplied R.13.4.4 and R.13.7 fields at the
certificate seam. The upper basis and rows, the three mass-transfer
families, suffix fee and mark alignment, machine witness, and the
remaining population bounds are still the explicit premises of the
winner constructor. In particular this is a conditional supplier for
R.13.ASM. It does not close the open installed mass-transfer or R.12
alignment obligations.
