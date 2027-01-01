# L.3.4.1 — corrected dependency and assembly audit

Paper verdict SOUND for the proposed interface and source generation.
The actual numerical inequalities remain unverified in this audit.

## Required union

Measured by inspecting the trees and source definitions. Use the
ledger at 6d36b31dc2, the bridge and pilot at b85406219b, and the
pair modules and assembly at b95fd4ebf. The pair branch alone lacks
JointLedgerBuild and is not a descendant of the corrected ledger.
Resolve those imports before building.

At the corrected ledger bookOf selects 8 on the last three blocks
and bookOf_radix_eq and bookOf_lookup_eq state both required identities.
The same selector now feeds buildMaskIn and the profiles in buildMatIn,
blockAtoms and the radix denominator in rawTailStep. This addresses
both dependencies in JointLedgerDependencyAudit2752. The coarse tail
still has no direct book input. Rebuild the bridge and all its users
on this union, including the separate pilot. A numerical proof or
time measurement obtained against the earlier ledger does not check
the new closed expression.

## Source replay

Measured by extracting the tick and pair modules and
docs/reduction/scripts/InteriorPairAll75_2752.py at b95fd4ebf into
a temporary tree and running that generator with --out pointing
at the populated src directory. It rejects differing existing files.
The 25 tick files contain the 75 required positive-denominator
weight identities. The 74 generated clauses and one assembly file
match. Assembly SHA-256 from that replay:

    9748d018b886da02bc03abdb7c71aeb0ef04e69edfa0c57ef2a1c2a1e1afaeec

The generator excludes (2,4). Checked separately by reading
Uniform2752InteriorPair_2_04 at b85406219b against weight_2_4
in Uniform2752InteriorBandTicks_q4. Both hex literals agree, the
pilot invokes pairBound_of_nat and exports pair_2_04 as imported.
The other branches are sorted by k and then q from 4 through 28.
The assembly rewrites the target by fastJointKernel_eq before
fin_cases and interval_cases. This matches the bridge conclusion
on Dated.kernel rather than requiring definitional equality.

## Acceptance boundary

Each natural statement still contains pairY fastJointKernel k q.
No precomputed value is substituted. After the positive denominator
and weight rewrites the required right factor is exactly
b times ((16 times 2^k)^q times 2^200). Thus the sources can be
reused without a new template. If even one decision fails on the
corrected kernel, the aggregate cs75 sum cannot rescue that proof.
The independent timing, memory, successful evaluation and physical
source obligations remain. No Lean evaluation performed.
