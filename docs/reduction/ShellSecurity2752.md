# Security assembly within 96000 new bytes

Section 1 assigns 322944 bytes. Use one dependent pair at the boundary
between the log signer and the final submission. All interface targets
here are design limits on new raw Lean, including imports and reports.
Charge helper proofs wherever they are first built. These are not earned
savings. Preserve the resource checks and the existing numerical budget.

In Short2755.Primary.RootGame.Alias29.External.Strong2754P with the opens
of Uniform2752ReaderLogRecord, use the following specialization of
LogReader.ofRecord. RowFactors is data, including a representative.

```lean
abbrev FixedLog (a : Adversary images2752.sizes) (Q : ℕ) :=
  Σ r : LogReader a Q,
    RowFactors (D := r.Dm) (fun _ => ()) r.Ut r.Us r.Ub r.Uo

noncomputable def fromFixedLog (same : images2752 = SignerLog.sub)
    (supply : ∀ (a : Adversary images2752.sizes) (Q : ℕ),
      380724 ≤ Q → Q - 2 ≤ 2^127 → Nonempty (FixedLog a Q))
    (a : Adversary images2752.sizes) (Q : ℕ)
    (lo : 380724 ≤ Q) (hi : Q - 2 ≤ 2^127) : Reader2752 a Q :=
  let z := Classical.choice (supply a Q lo hi)
  z.1.ofRecord (fun _ => ()) z.2 same
```

Select once for each admissible pair. The projections of one choice make
the four row equations refer to that reader. The log constructor keeps
one domain D, one Calls D and one book inclusion. Use Ut₀, Us₀, Ub₀,
Uo₀ specialized to them under constant raw-table and secret arguments.
Then fixedFactors gives the second projection by reduction. Use the
log physicalReader directly for the first. If fixedFactors does not
reduce after elaboration, construct the pair before hiding the local
reader definition. The unit record is justified only for these constant
rows. Inputs depending on a key need a different factorization.

The equality argument is indispensable. Equal buffer sizes cannot
identify experiments (two same-size programs returning different bits
already distinguish them). At c1134dff0 Images2752 still selects
Signer.image. Build the endpoint only on the aligned SignerLog.image
tree, checking submission equality there. Do not infer it from sizes.
Apply Narrow.security_images2752_rankStep to fromFixedLog and the
actual low, heavy and keygen bounds. Keep the old conditional theorem
under a distinct name if the unconditional target needs its name.

## Budget by producer

| Rows | Original B | New ceiling B | One producer |
|---|---:|---:|---|
| 1, 1.1, 1.6, 1.7 | 8352 | 4000 | Choice, image equality, final application |
| 1.1.1.3 | 8352 | 4000 | One enlarged log domain and subset projections |
| 1.1.1.5–7 | 36192 | 18000 | One Step.row upper proof indexed by level with three instantiations |
| 1.1.1.8 | 29696 | 20000 | Owner orders and carry for the actual owner row |
| 1.1.1.9–10 | 29696 | 18000 | RowsPremise and fixedFactors on these four rows |
| 1.1.1.11–12 | 19488 | 10000 | One law specialization and one panel per tag |
| 1.1.1.13 | 144768 | 14000 | Consume the single grid result of section 4 |
| 1.1.1.14 | 46400 | 8000 | Specialize transfer to that grid and score |
| Total | 322944 | 96000 | |

The upper proof still needs RecordedZeros at each level. The row
premise needs the actual local factorization, occurrence and replacement
facts. The owner proof still needs its order hypotheses. The last two
lines are application budgets because section 4 must produce the
bounds and transfer on the same draw. Call the log constructor inside
the section where that draw is fixed. Export FixedLog only. Do not
restate the entire gate telescope as a second section 1 theorem.

Specifically use one representation, live implication and positive-mass
converse on the same productFail, then the same panels and usable mask
for every absent-tag default. Use the same X in transfer and bounds.
One GridBounds proof suffices by [changeDefault](ShellInstalled2752.md)
for these slots. See [the specialization](PhysicalUniform2752.md). All these producer obligations remain
open wherever no concrete witness has been checked.
