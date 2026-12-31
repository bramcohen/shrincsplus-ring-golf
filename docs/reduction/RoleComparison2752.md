# Where the extra 24.8 MB goes

**The few-time signature proofs explain about 85% of the difference.**
Our planned route allocates 34,612,900 B to them against an estimated
13,569,390 B in the accepted submission. The other large difference
is the reduction shell. Tree work and program correctness are close.

The accepted submission at `a0ba3289c17b6f1a6d3c54db1ada88383f7c8125`
contains 984 files and **33,358,117 B**. Its margin under 32 MiB is
196,315 B. Our [residual plan](ResidualMix2752.md) is a conditional
forecast with multiple cuts already taken. It exceeds the gate by
24,600,952 B. Comparing to the smaller accepted size gives a difference
of 24,797,267 B. Only the accepted total is a measured submission.

| Proof role, including associated tables | Accepted B | Planned B | Plan minus accepted B |
|---|---:|---:|---:|
| **Few-time block security and its counts** | **13,569,390** | **34,612,900** | **+21,043,510** |
| Hypertree, search and mixed block budgets | 4,012,955 | 3,955,236 | −57,719 |
| Signer, verifier, keygen and program correctness | 11,293,176 | 11,176,301 | −116,875 |
| **Security reduction shell** | **3,308,891** | **7,299,387** | **+3,990,496** |
| Support library and machine primitives | 1,084,623 | 950,431 | −134,192 |
| Assembly and allowances | 89,082 | 161,129 | +72,047 |
| Total | 33,358,117 | 58,155,384 | +24,797,267 |

Assignments are at module granularity. The accepted Match/Unsent and
Match/Pair families mix tree and FTS work. Even charging **all**
4,012,955 B of accepted tree work to FTS and removing the 1,367,676 B
of unwritten FTS estimates on our side leaves 15,662,879 B, or 63.2%
of the difference. This tests two classification choices, without
claiming a bound under arbitrary reclassification.

## What should match

* **Program and tree.** Match/Machine combines large developments in
  S54KgMerged (`keygen_extent'`), KeygenTopOk (`signer`), BootPack
  (`signBoot_core`) and RvsPack (`pack_run`). Our SignLog,
  Verifier and Top proofs are spread across many small files.
  The data do not support a large net source saving just from
  reorganizing these files. Keep the common tree budget separate
  from each design's block-specific argument.
* **Reduction.** Their J9Sec.`ideal_secure_j9` and
  SkelSolution.`certificate_of_open` connect the estimates and
  executable programs. Our `images2752_security_of_bills` requires
  a reader for each adversary and budget. We expose intermediate
  obligations such as `installedPath2752_gates_pop` and
  `reassemble` across physical and probabilistic layers.
  The shell includes 1,246,076 B still to write. Even excluding it,
  the difference exceeds 2.74 MB. This looks like a longer route
  to a comparable purpose, partly due to our installed-state design.
  The inventory alone cannot show an obligation absent on their side.
* **Support and assembly.** Primitive field and machine work is
  comparable. Our assembly includes 156,111 B of packaging and
  unresolved import allowances. Those allowances more than explain
  its excess.

## Few-time blocks

Their Match/Paired, CodeW, PathIntegral and J9 series, S2795 pairing
and path proofs and S54W tables carry much of this cost. Their
`certificate_of_tables` also uses checked cases. Our K/T block design
requires separate product, chain and contact accounting. Both the
tables and the proofs around them are large. A different parameter set
does not justify substituting their numerical bounds.

| Planned family | B | Obligation and prospect of one bound |
|---|---:|---|
| FinalP and ProductScalar | 5,515,114 | Rank slices and per-cell root costs, including `RankCert.fullSlicesHold`. Shared induction is credible. A uniform scalar still needs to dominate every supported cell. |
| Chain | 5,436,413 | Warm, radius, repair, ordered and late charges. `numericUpper` and `filteredPrice` have different inputs. A common recurrence is more plausible than one constant. |
| Front sieve | 5,284,293 | Validate selected profile paths and column groups. Regenerate the paths exactly before attempting a weaker bound. |
| RetainedArithmetic | 2,767,777 | Per-box inequalities such as `lower33_35_1`. A single envelope would need to cover the extreme boxes. No such estimate established. |
| RetainedSelection | 1,561,183 | Polynomial-derived tables such as `table224`. Exact regeneration is available as a trial. |
| InteriorBand | 1,380,578 | Joint case costs including `transport_le_fast`. Binary exclusion could simplify some cases for 47 low μG. |
| Unwritten FTS work | 1,367,676 | Heavy and low suppliers in §§3 and 6. No independent deletion. |
| LargeFirst | 1,056,671 | First-date retained sums and spill. Dropping endpoint 20 costs three ticks. One bracket for every load remains unsupported. |
| OrdinaryHistory | 1,046,294 | Cohort certificates giving `rootClaim`. Parameterize by cohort before weakening the claim. |
| HighSource | 817,759 | Exact exposure identities including `turnExact`. Replacing half by one can double a charge. |
| PairedHigh and PairedLow | 181,343 | Only 173,867 and 7,476 remain under those prefixes. A replay-free bound is unproved. |
| Fusion | 0 | Removal already assumed in this baseline. Restore its cost if the replacement fails. |

Other FTS families include donor tables, incomplete rows, outside cases
and contacts. [PairedBudget](PairedBudget2752.md) and
[RouteMenu](RouteMenu2752.md) explain why numerical room cannot be
spent on each case independently.

## Where a shorter argument would matter

The estimates below split selected FTS families by the literal-byte rule.
No row identifies a one-to-one substitute. The leader also spends several
megabytes on its own paired proofs. The main difference is how many
separate expensive families our design needs.

| Family | Files | Table-heavy B | Other B |
|---|---:|---:|---:|
| Accepted Match/Paired | 195 | 753,457 | 4,172,180 |
| Accepted S54W | 28 | 3,489,032 | 127,552 |
| Accepted S2795 FTS subset | 171 | 112,551 | 2,150,237 |
| Accepted Match/CodeW | 67 | 56,548 | 1,588,532 |
| Planned Chain | 2,136 | 542,578 | 4,893,835 |
| Planned FinalP and ProductScalar | 1,122 | 1,841,868 | 3,673,246 |
| Planned Front sieve | 155 | 5,010,136 | 274,157 |
| Planned RetainedArithmetic | 1 | 2,767,777 | 0 |
| Planned RetainedSelection | 24 | 1,546,839 | 14,344 |

Prioritize proof design in Chain and FinalP, and exact data regeneration
in Front and Retained. Even eliminating every table-heavy FTS file at
zero replacement cost would leave 9,222,845 B over the gate. The FTS
allocation contains 8,346 existing modules against 495 accepted files.
Merging small files alone cannot explain the difference. For comparison
the program allocation has 3,097 modules against 189 accepted files
with almost the same total bytes. The counts exclude unwritten proofs.

## Three things to try

1. **Generate regular tables once.** Their table/check split suggests
   separating descriptions from kernel checks. Our selection and short
   sieve pilots together target **2,164,410 B** versus residual allocations.
   This uses actual trial file sizes, with integration still pending.
2. **Share block arguments.** Compare the grouped checks around
   PairedGrossInvoice and PairedEntryProofs with our separate FinalP
   and Chain cases. Removing one tenth of their combined planned
   10,951,527 B would save **about 1.10 MB**. This is a design target.
   The [rank sharing trial](RankReuse2752.md) demonstrates 117,159
   raw B of the opportunity before pruning and kernel validation.
3. **Shorten the reader handoff.** Test a common interface at the
   point where physical evidence feeds the reduction, analogous to
   the accepted top-level certificate assembly. A 20% cut in the
   2,222,633 B Reader, Nonce and Transport shell subset would save
   **about 445 kB**. This is a target requiring a new proof.

## How to audit the attribution

With table-heavy files separated using the same 25% numeral or long
string byte rule in both trees, tables alone are 9,546,658 B accepted
and 18,442,341 B planned. Of the FTS totals, 5,134,382 and 15,378,107 B
respectively are table-heavy. The remaining FTS proofs differ by
10,799,785 B. These figures partition the earlier totals.

| Accepted folder | B | Primary assignment and exceptions |
|---|---:|---|
| Match | 13,280,748 | FTS 7,248,867, tree 3,806,930, reduction 1,791,747, rest program, assembly and support |
| Match/Machine | 11,176,977 | Program with 517,362 B primitive support |
| S2795 | 3,525,282 | FTS 2,262,788, reduction 814,535, tree 206,025, rest common work |
| S2795/Machine | 544,101 | Program 272,580 and support 271,521 |
| S54W | 3,616,584 | FTS, especially Radix7, Bins7 and Windows |
| M167_2832 and Machine | 415,589 | Split counts 316,141, reduction 29,820, support 69,628 |
| S54 | 345,579 | Reduction |
| Bgs4/Ext2899 and Security/WaveD | 327,210 | Reduction |
| S54F | 125,010 | FTS |
| Root | 1,037 | Assembly |

Run `python3 -I -B docs/reduction/scripts/RoleComparison2752.py DIR --files`
with the ResidualMix inputs plus the pinned count ledgers. The flag
prints the mapping for **every file** with an example declaration and
imports. Mixed files get one primary role. For example PairTab imports
PairCheck, Unsent60RootChecks imports PairTab, and PairUse consumes
Unsent60RootChecks. We charge that chain to mixed tree budgets.
J9Sec imports CodeWJ9Prices and PathIntegral and consumes PairedGrossRows.
We charge this chain to FTS. SgReloc and VfReloc stay with the program
even when rich in literals. The script also prints the alternative
table-first classification.

The accepted ledger records path, size, literal bytes, long-line bytes,
imports, theorem names and definition names in Git tree order. The plan
ledger records module, leading namespaces, imports, machine token count
and literal bytes. These are external count extracts. No accepted source
was copied, executed or built.


To verify both extracts against their inputs, provide the pinned plan
modules in hand-src as in ProofBudget. Pipe the accepted Git tree as an
uncompressed read-only archive stream, without unpacking anything.

```sh
git -C "$ACCEPTED" archive --format=tar a0ba3289:submission |
  python3 -I -B docs/reduction/scripts/RoleComparison2752.py "$DIR" --recount
```

The recount matches 984 records in the accepted tree and all 16,027
input records before cost filtering in the planned tree. No submission
commands run in this check.
