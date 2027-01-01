# Source audit of the signer closing and unread declaration pointers

## CERT.3.2.7.C

**SOUND at the actual pinned declaration**. Commit `f17097834f`
introduces `Alias29.U2752.LogCap.Price.closing_concrete` in
`src/SignLogCapMomentClosing2752.lean`, and registers that module in
`lakefile.toml`. The source file has blob
`f6a048e07cf26363b19a8c384a1aae4ab9fc428b` at the pinned commit and at
the audited tip of `bundle-0101e`. The checklist currently names the
paper's module stem `SignLogCapClosing2752` and the consumer's binder
`hclosing`. It should name `SignLogCapMomentClosing2752.closing_concrete`.

The theorem's type after the parameters `sk m i j r0` agrees with the
`hclosing` binder of `tail_concrete` in `SignLogCapMomentTail2752`.
Given a sample in the initial event, an unfinished prefix at the
rejection address, a fuel-limit bound and the inactive-count
disjunction, it gives equality of the compression count at that prefix
and every later fuel. The core argument needs the unfinished prefix,
the rejection address and the ordering of the two fuels. Write the
later fuel as `t + d`. `split_compressions_unfinished` splits the
later count into prefix and residual counts. `LogCap.reject` at the
installed exit window gives a `FixedSegment` with zero allowed
compressions. `FixedSegment.sound` at fuel `d` bounds the residual
count by zero, including when `d = 0`. Adding the residual count thus
leaves the prefix count unchanged.

The supplied theorem consumes the concrete endpoint hypotheses.
It has no explicit dependence on the continuation room or rate
inequalities in CERT.3.2.1. The tail still has to supply the actual
unfinished prefix and its PC. The pinned file contains
`#print axioms` for both declarations.

## CERT.3.2.7.U

The pinned declaration at `b8c7e4d29b` is
`SignLogCapMomentUnread2752.hunread_of_gaps`. `hunread` is the intended
premise name. The pinned theorem takes `EntryGap`, `StepGap` and the
live cut equation. `before_cut` inducts over actual cut indices
using the predecessor cut and the two supplied gap hypotheses.
It gives the allowed calls before the cut. The live cut guard gives
`i < 2^25`, and the seed, tag and earlier scan indices in those calls
exclude the scan query of cut `i` by `scan_not_before'`. The
existing conditional verdict and the two open image hypotheses
still apply. This note records the exact declaration pointer.

These are source checks. Kernel builds and axiom output are separate.
