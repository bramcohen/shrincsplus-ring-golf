# Canonical unreadness and shared prefix build list

Use the modules in each row together with tools/build.py on
`g6elm/moment-be102` at `2c59fc499d35f5dea11f179c4cab7d1dfa753c52`.
The source for comparison is the shared sheet audit revision
`5051c1de8b29e2decace029414ad4035a3c19ab0`.

| Unit | Modules |
| --- | --- |
| CERT.3.2.7.U.u1 | SignLogCapMomentUnread2752 |
| CERT.3.2.7.U.u2 | SignLogCapMomentPaidInitialBank2752 |
| CERT.3.2.7.U.u3 | SignLogCapMomentPaidBankSkip2752 SignLogCapMomentCutQueries2752 |
| CERT.3.2.7.U.u4 | SignLogCapMomentPaidBankInduction2752 |
| CERT.3.2.7.U.u5 | SignLogCapMomentPaidBankInduction2752 SignLogCapMomentCutQueries2752 |
| CERT.3.2.7.U.u6 | SignLogCapMomentCanonicalShared2752 SignLogCapMomentReplayKeys2752 |
| CERT.3.2.7.0.u1 | SignLogCapMomentPrefix2752 |
| CERT.3.2.7.0.u2 | SignLogCapMomentShared2752 SignLogCapMomentSharedTail2752 |
| CERT.3.2.7.0.u3 | SignLogCapMomentSharedTables2752 SignLogCapMomentCanonicalShared2752 |
| CERT.3.2.7.0.u6 | SignLogCapMomentHTFrameBudgetLayout2752 SignLogCapMomentResidueCutoffSupply2752 |

## Scope of the source check

Run `python3 tools/replay_notes.py signer_moment_build_2752` with both
commits available. The script signer_moment_build_2752.py compares
the full text of each listed module after the specified fixes.
CutQueries, PaidBankInduction and PaidBankSkip open just `calls`
from Uniform2752.Asked. The map and query bind lemmas are in the
surrounding LogCap.Price namespace. The check also verifies each
module's registration in the Uniform2754 library.

The replay compares four more dependencies byte for byte after
applying the following changes to the audit sources.

* PaidCanonicalBoot uses `topPrefix` in place of the local name `prefix`.
* PaidHTPassPadding uses `metadataRun` in place of `meta`.
* TopTrace imports SignLogHT3LeafReturned2752 to supply
  `BootProof.top_of_front` to both TopTrace and PaidCanonicalBoot.
  LeafReturned itself imports the previous dependency, LeafEntry.
* SeedLive is unchanged.

The replay counts three occurrences of each renamed local in its
audit source and checks that the resulting file matches exactly.

The integration uses
the earlier bank interfaces at
`88d45a0c7e7235f73bdd2f5118c690a354c8db7e` with the green adaptations
of the canonical scan. The physical Owner extensions belong to a
separate handoff. Checking the dependency closure requires a Lean
build on the integration revision.

## Remaining gap

The last row covers the written clock and catalogue lemmas.
`ht_clock_of_supplied_joins` takes `FrameCutoffSupply` as a premise.
Constructing this supply from the completed labels at the old
widths, including the widened HT0 prefixes, remains a gap.

Measured by source replay, the 10 rows cover 13 distinct modules.
Three modules have the single open correction described above.
The other ten direct sources match the audit byte for byte.
