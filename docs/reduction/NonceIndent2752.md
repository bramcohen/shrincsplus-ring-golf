# Indentation in declaration statements and proofs

## Census updates

| Row | Edit | Stage | Owner | Evidence | μG | Source Δ B | CPU Δ s | Risk |
|---|---|---:|---|---|---:|---:|---:|---|
| 10.4.5 | IN1 residual S | 3 | astra-w22 | NonceIndent2752.py and argument below | 0 | −108904 | 0 | high |
| 7.10.1.7 | IN2 four-root supplier only | 3 | astra-w22 | NonceIndent2752.py and argument below | 0 | −130188 | 0 | high |

These are conditional changes to a submission copy. They spend no
security margin and remove no launches or kernel obligations. Keep the
current editable sources. No checking speedup is assumed.

## Calculation

Run `python3 -I -B docs/reduction/scripts/NonceIndent2752.py manifest.tsv PROJECTION`
with the four-root manifest of NonceSignerHeaders2752 at 8b8e4c06a and
the S projection of NonceSpacing2752 at 9a50903ef. Supply a final
whitespace-separated file of excluded module names to reprice. S uses
the extra exclusions of GateVerdict2752 at 02b9886df. Matching source
length at the frozen base is only a screen. The supplier uses exact
blob identities. The two sets of names are disjoint.

| Input | Files | Changed | Gross B | Of which theorem B | After largest 250 files restored |
|---|---:|---:|---:|---:|---:|
| S | 2565 | 2402 | 217809 | 188096 | 138727 |
| Supplier | 2077 | 2047 | 260376 | 235649 | 153535 |

For each screened unindented declaration take the contiguous indented
continuation lines. Ignore blank lines. Sort the distinct positive
counts of leading ASCII spaces. Replace the i-th distinct count by i,
starting at one. For example 2, 4, 4, 8 becomes 1, 2, 2, 3. Strict
increase implies the i-th original count is at least i. This gives the
pointwise minimum among assignments preserving equality and strict
order between line starts and leaving column zero fixed. Sum the
differences. Count no space between tokens on the same line, no
documentation, no headers of scopes, no variable commands, no print
commands and no identifier shortening. This separates the proposal from
SH1–5, operator spacing and the name dictionaries.

The census credits half the gross rounded down in each set. This
withstands any 250 file reversions in each separate original screen.
Recompute on surviving commands after pruning or proof replacements.
In particular remove overlaps with leaf deletion, obsolete branches
and any estimate that already prices compacted declaration bodies.

## Acceptance

Line-start order alone does not establish parse equality. A continuation
can be compared against an interior token column. Comments, tactic
blocks, nested terms and changes to command boundaries need checking.
Require the same parsed commands modulo positions, the same elaborated
declarations and attributes and the same axiom reports. Revert failures
at command or file granularity. Check the final combined copy including
any changes to internal spacing, then rerun the clean verifier and kernel.
Until validation the guaranteed saving is zero.
