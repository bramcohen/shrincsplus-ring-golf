# Incremental signer sources at the projected security boundary

At GateVerdict2752 revision 54a7651b9 the projected two-root plan
leaves 2054339 B for new suppliers and integration. The current
signer route alone would exceed that allowance by about 9.54 MB
with the three import changes. The exact assembled graph is unknown.

Run `python3 -IB docs/reduction/scripts/SignerClosure2752.py --cuts --boundary PROJECTION`.
Use the frozen S directory. Add `--manifest` to print the role, module,
Git blob and bytes for every new source. The digest of those sorted
tab-separated rows with LF ends is
`a7ccdeff471d087ecff867fe29232732b3f3d423860b73d6f26ee9b54d75e4ce`.

## Where the two estimates meet

Start a walk from the indicated signer sources. Stop immediately at
any module name in sizes.tsv. This grants the full projected S graph
for free to the signer even when its implementation or imports
changed. Use the same pinned overlay and redirects as the three
import changes in SignerResourceTrade2752. Count new paths once.
The raw variants omit the three changes. A name match does not check
availability of individual declarations. The 485 unresolved imports
in the earlier unrestricted walk do not imply 485 missing suppliers
here. Every path now ends in known source, external imports or S.

| Roots | Additional modules | Additional B | S boundary names |
|---|---:|---:|---:|
| Four before changes | 2528 | 13587292 | 261 |
| All cited before changes | 2871 | 17280110 | 306 |
| SignLogOwnerComplete2752 after changes | 2072 | 11568931 | 213 |
| SignLogBootComplete2752 and SignCallFloor2752 after changes | 1031 | 6560036 | 173 |
| SignLogCapLocalWitness2752 after changes | 298 | 2007377 | 89 |
| Four after changes | 2077 | 11583518 | 213 |
| All cited after changes | 2430 | 15292628 | 269 |

The four roots are the three rows above the four-root union. The
last row includes the 164 primary Lean citations at 8b8208eba.
This inventory includes intermediate evidence which may be eliminated
at assembly. At all 213 boundary names in the four-root result,
the source lengths match S. The broader inventory also encounters
Alias29ColumnSplit, a recovered S module. The projection may omit
transitive imports of boundary modules replaced at integration.

Charge 12288 B of allowances for the three changes without any
additional credit for the five HT3Launch files already in S. Then
11583518 + 12288 − 2054339 = 9541467 B over. The 2276448 B of
Uniform2752LowTables are in the broader inventory only. Allowing
the earlier 2144396 B run saving there gives
15292628 + 12288 − 2144396 − 2054339 = 11106181 B over.
Do not subtract the three import savings a second time.
The unadjusted S price excludes other missing suppliers and any
subsequent repricing. These are conditional scenarios.

## The largest sources of growth

The following increments are disjoint in this exact order. Each row
adds its own imports before the first S module and skips every module
already charged. Interchanging rows changes the attribution.

| New root after SignLog prefix and before 2752 | Added modules | Added B |
|---|---:|---:|
| BootComplete | 1031 | 6560036 |
| S11Complete | 594 | 3151861 |
| UpperAssembly | 109 | 585352 |
| OwnerReferenceCarry | 1 | 1194 |
| OwnerPhysical | 334 | 1266969 |
| OwnerComplete | 3 | 3519 |

The owner proof uses physicalOwners to instantiate installedCompleteOfOwnerRows.
Its retained reader client requires completeness. Removing the physical
proof would leave that hypothesis open. The most valuable redesign
would share the boot execution and S11 evidence with a smaller
interpreter proof while keeping the same actual run, fixed hash,
failure and resource theorems. The import walk provides no replacement.

As a sensitivity check, deleting comments by a text pattern accounts
for 723962 B. Removing command groups such as imports, scopes,
variable headers and axiom reports accounts for 1632086 more.
Removing text from each remaining `:= by` to the next top-level
line accounts for 5338812 more. Even this unusable projection leaves
3874071 B. The heuristic can misclassify nested syntax, includes
some proof terms in the remainder and produces no source files.
Keep all required proofs and axiom checks. This calculation is a
diagnostic of scale, not a valid saving or a lower bound.
