# Audit of the direct row changes in NonceSplice and NonceJoint

Conditional pass for the changes at 9a225f02b with the two
input disjunctions of ReaderPhysicalNormalizedSource d8f0aeca2
included on **both** row constructions. Inlining just the cache
field of the old wrapper drops extraRecorded and quarterExam.
Install the first for inactive low rings and the second for
present active quarter packets at the genuine operands. Without
them the inactive RecordsLeaf proof and active readExamined
application need additional hypotheses. Retain the separate
held clauses in keep and fixed from scanInput.

The construction order can be made particularly explicit.
Use scanInput followed by the two disjunctions and direct
MenuSource.build. Call this signed row family R. Define s t
using returnSource's displayed tuple with R in place of scanRows.
Set the final family to

    fun t => { R t with signing := (s t).install D (R t).signing }

This produces the same projections as rebuilding with the new
signing fields. Source.install only sets selector and rows.
Moving that single update under MenuSource.build also works,
since build only changes input. This gives literal sourceRows
for the final family and the supplied proof at the same member.

Check two distinct projections. SignedRow.menu in
ReaderInstalledExpanded2752 changes point on input. Therefore
the compiled menu used in s t is unchanged, since compiled in
ReaderInstalledCompiled2752 computes root cells from the same
pair and ordinary hash and the tree from the same packetKey
and coins. But Signing.menu in ReaderInstalledPanel2752 sets
payload from reply and can change. Use the actual new signing
in the existential of Fits. Source.prior takes the **old**
(R t).signing argument and concludes PriorNode for the installed
one. This is precisely the last application in returnPrior.
The membership proof for both held clauses in scanOptional is
still Or.inl (Or.inr mem). scanOfMembers then maps getD over
the optional equality. No scan under a different fallback
has been transported.

For the readout use the direct CacheEvidence of d8f0aeca2 with
constant tier and cap as specified by NonceSplice. Invoke
poolReadout once on the final family. The inactive implication
uses the AtPlace projection only after unkept and trialKept.
The final inputs line of ReaderPopulation takes the unusableMass
identity and both bounds at this same b. The readout witness u
and b remain in the same existential package. This checks the
row changes only, conditional on Room, the actual normalized
visit and prior comparisons, RunGrid and the source law.
