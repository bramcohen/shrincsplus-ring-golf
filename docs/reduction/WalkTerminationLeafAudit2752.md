# CERT.8.ASM termination assembly source audit

**SOUND as a conditional assembly** at
`49d6ba9366aa819d78837c08393b5360d8107f32`.
The exact declaration is
`Alias29.U2752.LogCap.Reserve.termination_of_walk` in
`SignLogCapTotalTermination2752`. It takes a
`KeyEvidence images2752 A` and
`∀ h x, WalkAtTop h x`. It concludes `SignerLog.sub.Termination`,
which is the installed `images2752.Termination` by `SignerLog.sub_eq`.

For each h and sign input x, `witness_of_walk` obtains a tree,
mark and packed top path from `BootProof.packed_metered x.1 x.2 h`.
The path's allowances are 609,051 blocks and 7,299,987,591
ordinary cycles. The lower supply uses that same tree and mark.
The walk premise supplies `OwnerStart.Walk` for those values and
that exact top path, at every i and j. Then `OwnerStart.owner`
gives the owner continuation required by `Witness`. This order
fixes the tree and mark before instantiating the walk premise.

`Witness.local_run` adds the entry, local scan, paid rows and
rejection segment, and `Local.terminates` applies the reserve
induction to the resulting closed path. The cap allows at most
138,672,206 blocks and 50,692,089,955 ordinary cycles, giving
68,719,476,735 total cycles. That is one cycle below the limit.
`termination_of_witness` applies the three-case submission
assembler to that signing bound, the key path from the evidence
and the closed `verify_terminates` theorem.

The recorded checklist edges are `CERT.8.1`, `CERT.8.2.1`,
`CERT.8.2.ASM` and `CERT.8.3`. The two explicit arguments
are the evidence of `CERT.8.2.1` and the still-open walk of
`CERT.8.2.ASM`. The key termination inequality is derived
inside this assembler from the evidence path and fit.
The verifier inequality is also consumed internally as a
closed term. This is compatible with both field-level edges
if the checklist records the proofs used inside the assembler.
The actual walk argument remains open at this revision.

Census 7.7. Source inspection only. The cycle figure is the
source's exact bound, and no VM build or axiom result is claimed.
Certified value and Lean source deltas are zero.
