# Sharing the search step proofs

At bundle E commit 1aac672a7d, the tracked import graph reaches all 60
Alias29Sr modules from each of Uniform2752CertificateReduced and
SignLogCompleteAssembly2752. The modules occupy 1,174,092 source bytes.
Their primary shared proof unit is the application of symbolic execution
to a slice of the same instruction image.

## Slice-step lemma

Write `off = BitVec.ofNat 64 (4 * i)` and `codeAt = b + off`.
Suppose the full code is resident at `b`. Take the slice of length `len`
starting at `i`; assume `i + len ≤ code.length`. Let a symbolic run of
that slice from 0x1000 produce result `r`. Assume the slice is PC
independent, the actual state `s` has PC `codeAt`, and the obligations
of `r` hold at `s`. Set the destination to

```text
t = r.st.toState s (r.pc.eval s + (codeAt - 0x1000))
```

If `r.cycles = r.steps`, `t.pc = ad b p`, and
`regFilePreserved cl r.st.regs = true`, then
`Stp image b r.steps p cl s t`.

Apply `CodeAt.sub` to transport the code-location hypothesis to the
slice. Apply `symRun_reloc` to get the actual `Steps` proof with the
symbolic step and cycle indices. Substitute their equality to use a
single index. Use the stated PC equation for the second field of
`Stp`. The last field is `SymState.regsPreserved` with the given
register-file check. The destination remains definitionally the same
as the destination in the existing proofs. The register-value and
memory assertions that follow the `Stp` field therefore use the same
witness and retain their current proofs.

Place this lemma immediately after `Stp` in Alias29SrSort, where its
arguments and all three constructor facts are already available.
Concrete callers can use reducible proof arguments for the PC
independence, cycle equality and register-file check, and use the same
slice-bound proof as before.

## Destination equations

The projection equation for `SymState.toState` reduces the concrete PC
claim to a statement about the symbolic PC expression. For an evaluated
PC `x`, use `bv_reloc_off` with
`off + (x - 0x1000) = BitVec.ofNat 64 (4 * p)`.
For an evaluated conditional PC, use `pcT` when its Boolean test is
equivalent to the output branch predicate, and `pcF` when the test
is equivalent to the negation of that predicate. The two per-branch
offset equations remain separate hypotheses. These three helpers can
take the symbolic evaluation equation first. All matched callers
currently reduce that equation by unfolding the symbolic result and
the evaluator. The Boolean-to-proposition proof remains at each branch
site since its comparison and polarity vary.

## Source measurement

A strict textual pass over the 60 tracked modules finds 107 matching
slice constructor blocks, 82 straight-line destination proofs, and 54
conditional destination proofs. The proposed calls shorten the
matched source by about 15.4 KB before helper definitions and any
additional proof arguments. This is a raw-source count. Retained
declaration selection and packaging may reduce the actual benefit.
The measurement gives no packed-size or VM credit.

## Retained-size follow-up

Declaration shaking with the approved v13 tool at 8d62cda3ff uses
Uniform2752CertificateReduced, SignLogCompleteAssembly2752 and Images2752
as module roots and certificate_reduced, images2752_certificate_of_inputs
and images2752 as declaration roots. It leaves 58 modules and 456,382 bytes
in the Alias29Sr family. Applying the same textual rehearsal to those
outputs finds seven slice constructors, seven straight destinations and
three conditional destinations. Together they account for only 1,046
gross bytes before adding the shared lemmas.

The 15.4 KB source estimate is therefore unsuitable for sizing this
change. The proposed relocation factoring does not meet the 10 KB
retained savings floor on these roots. Keep the three-block pilot
separate from the integration branch. A different candidate would need
to reduce retained proof bodies, such as batchP_spec or fillP_spec, and
be measured independently.

A second v13 R4 run on the nine-file source rehearsal confirms the
result. It retains the same 58 modules and 1,036 declarations, versus
1,032 before the change. Its output is 457,213 bytes, an increase of
831 bytes over the matched baseline. This rehearsal was measured as
source and was never submitted for Lean validation.
