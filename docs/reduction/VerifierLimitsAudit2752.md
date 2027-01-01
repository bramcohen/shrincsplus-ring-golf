# CERT.4–6 verifier limits audit

**Verdict SOUND by source inspection at checklist revision
`392d492523`.** The common supplier is
`Alias29.U2752.Verifier.LayerBudget.limits_proved` in
`VerifierLimits2752`. Instantiate its two image arguments with
`Keygen.Image2752.image` and `SignerLog.image`. Its local
submission is then definitionally `images2752`. The first,
second and third conjuncts give CERT.4, CERT.5 and CERT.6.
`SignLogCompleteAssembly2752` makes exactly these projections
at `7a4833096`.

## Execution bound

`limits_proved` applies `limits` to `remaining_proved` without
additional assumptions. The latter specializes the draw-to-tree
layer segment to each parsed signature and every layer. Its
`FixedSegment` covers the part from the draw to the tree entry
and may finish early. In `VerifierBudget2752.close`, the
loader's continuing postcondition supplies both the accepted
digest and the successful unpack. If all unpacks fail, a
continuing loader state contradicts that postcondition. In
the remaining case the emitted loader state gives the exact
first layer entry. The four layer paths compose with the
inter-layer segments and final segment, and the profile
bounds weaken the total to 2257 compressions and 208619 ordinary
cycles. The same hash is used by the loader, the four layer
segments and the exit. No accepted-output premise is needed
for the conclusion.

`fixed_verify_limits` applies `FixedSegment.sound` at the
direct verifier run's fuel to obtain both resource bounds.
It combines the ordinary count with 130 cycles per compression.
The compression field instead compares the block count to the
integer bound from `compression_limit_iff`, with the exact
signature size `2752`. All bounds are universal in the hash
and the direct verification input.

## Exact comparisons

The arithmetic below was evaluated directly from the source
constants.

- CERT.4 uses `208619 + 130 * 2257 = 502029`.
- CERT.5 uses `2752 * 200 = 550400`, leaving 48371 cycles
  between the proved ceiling and the competition limit.
- CERT.6 uses `5024 * 2257 = 11339168 ≤ 11340992 = 4121 * 2752`.
  At 2258 blocks the left side is 11344192, so 2257 is the
  largest permitted integer count.

The fourth conjunct bounds verifier termination only. The
whole-submission termination field has separate key generation
and signing obligations. The supplier module has no direct
`#print axioms limits_proved` command at the audited revision.
The queue should inspect the named declaration's axioms when
checking the three leaves. No VM or axiom report is recorded here.
