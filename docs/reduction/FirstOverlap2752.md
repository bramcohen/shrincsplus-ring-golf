# Low replacement after the Warm owner split

Use this price **instead of** [FirstMargin](FirstMargin2752.md)
when accounting for the full scalar substitution. Same numerical
test after [FirstSmall](FirstSmall2752.md). The graph target must
also remove Uniform2752RetainAssembly. This was implicit in the
proof at hM1 but missing in the first size script.

Use the two inputs of FirstMargin2752.py with FirstOverlap2752.py.
The script needs 9016e1756c17d8729bb82883a879a02b7c47cee1 and
its stack base in the local object store. It overlays the 44
changed Lean sources on the #623 graph. This is a source import
model only. Stdout SHA-256 is
bf7b3bab950aaa8b2bc12cbb6e927f6336762a0aa47e0deb3ca9943a4df93d39.

Four surviving direct consumers need edits.

| Consumer | Import to retire |
|---|---|
| Uniform2752CertificateReduced | Uniform2752CertificateJoint |
| Uniform2752FinalAssembly2752 | Uniform2752RetainAssembly |
| Uniform2752LocalFourM1 | Uniform2752LocalFourNatural |
| Uniform2752M1 | Uniform2752Receipt |

Keep the separate Heavy and security implications. Replace the
low fields at the consumer by the scalar conclusion of FirstMargin,
using FirstFour for the scheduled part at dates 28 through 31.
Do not attempt to derive CommonPairRows. Leaving that interface
brings back RetainJointDefs, hence LocalFourJoint and ChainRimWarmSweep
through RetainStructure. After the overlay, leaving RetainAssembly
costs 860 extra modules with 2,145,521 known R4 bytes.

With all four edits the target module set is identical before and
after the overlay, also if the independent ShiftDeck cut is absent.
The baseline changes by 308,350 known R4 bytes with that cut and
1,147,717 without. Credit neither change to this proposal. Use the
original simultaneous baseline, with the signer substitution.
Outgoing bodies total 3,631,713 known R4 bytes and incoming bodies
398,002. Charge five incoming files absent from the stage at their
full 17,162 raw bytes in addition. Give no credit for unstaged
outgoing files. Using the same conversion and replacement allowances
as FirstMargin gives 505,504 / **1,110,064** / 1,714,624 estimated
packed bytes saved at 60 / 75 / 90 percent realization. These
figures include the FirstMargin proposal. They remain conditional
on the feasibility of the replacement proofs and their size.
