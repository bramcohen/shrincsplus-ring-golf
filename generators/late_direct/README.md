# Direct charges for loads 3 through 6

To build the extra tables above the prerequisites of
`Uniform2754ChainPrefixProofAggregate`, run these commands from the repository root.
Use a generated source directory on the Lean search path for OUT.

```sh
timeout 120 python3 -B generators/late_direct/generate.py OUT
timeout 90 python3 -B generators/Uniform2754TerminalSeven.py OUT
timeout 90 python3 -B generators/Uniform2754ChainLateProofDpDirectFees.py OUT
```

The first command emits 216 modules and checks the SHA-256 manifests before
publishing each family. It uses Python 3.10 or later with the standard library.
The terminal generator supplies three shared modules (Rates6c0, Rates6c1,
DeckB5N3) and the final command supplies DirectFees. The target is
`Uniform2754ChainLateProofDpDirectLow`.

* The 190 end modules include the FastEnd books, memo tables, degree-29
  extension and Chart41. The generator computes the coefficients from
  UniformSum.json and the bill in Alias29PinAllScalar.lean. It includes the
  small Verify and Swap proofs as sections of Alias29EndTools.
* The 26 prefix modules encode numeric witnesses recovered from the original
  development tables. The XZ files contain JSON. The deck rows give integer
  coefficients by block, early and late counts, flags and tag. The generator
  computes the radix and packs the coefficients at both degrees. Trace rows
  contain fine or pooled state coordinates and values. Block pages contain
  sorted integer keys and hexadecimal values, packed at the minimum bit widths.
  Steps are the two sequences of hop costs in increasing index order.

The digests check reproducibility. Lean checks the witnesses. The twelve
whole-cell bounds equal the direct tick allowances exactly. The theorem
`Rows.weightedDirect_of_high` still requires the direct inequalities at loads
7 through 28.
