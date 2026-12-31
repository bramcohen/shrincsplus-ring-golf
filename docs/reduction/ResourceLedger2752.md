# Resource allocations for the 2,752-byte proof

[Step census](StepCensus2752.md) rows 10.7, 11.5 and 12.5 are the
three views of one allocation. Read the same suffix in all three.
Other rows check or reduce those totals and consume no second allocation.
The targets are planning choices. They do not demonstrate feasibility.

## Accounting

The [gate plan](../Uniform2754GatePlan.md) gives 32 MiB, 1,000
entries, 8 MiB per file, 600 minutes on two CPUs and 24 GiB with
no swap. Allocate 27,852 KiB, 850 entries and 6.8 MiB per file.
Cap the sum of planned serial work at 30,600 seconds including export
and kernel replay, leaving 5,400 seconds without relying on parallel
speedup. Actual elapsed time still needs a clean verifier run. Reserve
4 GiB and assign two concurrent processes at most 10 GiB each.
The same slots are reused across all families. Adding peaks across
sequential jobs would not estimate the verifier peak. Measure the
whole process group, including mapped files, separately.

The heavy, retained, interior and late targets cover suppliers that
are absent or only partly represented in the two-root model. The
shared allocation absorbs the remaining dependency cone. One numbered
cell receives one budget even if its implementation shares a module.
Shared code has its own line. Reconcile these allocations against
the actual merged manifest before treating any margin as available.

* **accept** means the evidence covers the allocated scope within budget.
* **redo** calls for a complete comparable measurement.
* **redesign** calls for a smaller representation or cheaper check.
* **serious** flags a threat to a gate, including a measured cost at
  least twice the target or a modeled workload that could exhaust it.

## S · projected source bytes

Use ShrinkExcluded2752.py at `bramcohen/astra-w23-shrink`
`315d20a4c`, with the full ShrinkRunWidth2752 tree and the listed
excluded inputs. Keep its base `cae8a714ff` and two roots SecurityClose2752
and SecurityBands2752. In extended_projection use `315d20a4c` as RECENT
and append these redirects, using the script's u and rim prefixes.

```python
swap(rim,'OneData','OneMade')
swap(rim,'ScaleStage','ScaleBuilt')
swap(rim,'ScaleTwo','ScaleDuo')
swap(u+'ChainRadiusProofJoint','Base22','Rows22')
swap(u,'U','V','456')
swap(rim+'Reduced','Bank','Rank','0123')
swap(u+'ChainDetailed','Mean','Odds')
swap(u+'ChainDetailed','Data','Bits')
```

In the final graph traversal read all modules whose paths occur in
`git diff --name-only 9b5586cc3 6263f64d0 -- src` directly from
`bramcohen/astra-w23-product` at `6263f64d0`, in preference to any
cached row. Apply redirects to their imports too. Deduplicate by module,
check acyclicity and count the import length changes. This produces
8,695 modules, 998 redirected edges and 53,042,366 bytes. The 56 private
modules total 653,116 bytes. Even deleting every private byte leaves
18,834,818 bytes above the gate. Source bundling and the outstanding
supplier implementations are outside this model.

SHA256 of sizes.tsv is
`430bf47e3e789fffa19e2c315da9b6a3e0c020190e531a96d465ed75f369cf13`.
SHA256 of redirects.tsv is
`b015389242554292d940aec9436f35c6af95b2e8bf09d31a77696f3b0bc5766a`.

## C · partial queue costs

The queue report capsplit3_costs.tsv for job
`P-20261230T032701-primary-capsplit3` has 846 unique module names.
Sum seconds and maximize peak_GB, keeping the report's units.
845 successful rows total 140,898 seconds. ScalarCellsC contributes
1,977 seconds of unsuccessful work. These observations include neither
a complete build nor a complete replay. The 651 FinalPProduct rows
alone total 125,184 serial seconds, including the failure. At perfect
two-way parallelism even the 123,207 successful seconds would take
61,603.5 seconds. This work would exceed the wall limit before the
rest of the proof. The peak is 15.8 reported GB in ScalarCellsD.
The scalar split and folded checks need their own measurement.

Use the same first-match partition for S and C. Under the prefix
Uniform2752FinalPProduct, assign numbered Cell modules by load and
width. Assign StepG, Guard and GBank suffixes to the guard bundle at that pair. Include StepC for loads 7 and 8 because these combine checks.
They may also check radius and well-formedness. This is whole-module
accounting. GBankQ is shared by load. Split the remainder by Scalar,
Rank, FullLow or EBank, then residual Product. Outside this prefix,
match in order Reader or Coupled, Keygen, Verif, Image, Sign, Interior,
LateSum or WalkGuardGrid, Quiet or FinalPGuard, RimArithmetic, Chain,
Paired or Ordinary, FinalP or Columns, Transport or Outside, then
residual. The ledger groups these names under the corresponding
families. Neither file provides isolated measurements for the 44
applications of the generic aligned bounds. An absent match has
unknown cost. The two snapshots have different module sets.

## Separate workload estimates

These are planning scenarios and must not be added to S or C.

* H3 has 741,603,853 modeled emissions for 408 dates. At 19,000 to
  52,000 emissions per second one pass would take about 3.96 to
  10.84 CPU hours. The proxy rate comes from another kernel.
  The 4,000-second target needs at least 185,401 emissions per
  second even with no other costs. See HeavyResourceChecks2752 at
  `bramcohen/astra-w20-census` `1dd482577` and the front inventory
  at `3ebc95883`.
* LowBillDimensions2752 at `bramcohen/astra-w17-census` `0c7ff8993`
  counts 1,818,374 bytes for retained and source families,
  22,533,051 for interior and history, and 16,177,836 for late
  and fold. The filters include unused modules and omit dependencies.
  For the interior, 391,919,734 dense products must average at most
  6.89 microseconds each to fit 2,700 seconds before setup or replay.
  Even 10 microseconds would require 3,919 seconds. A sparse or
  shared calculation needs a measured comparison.

HeavyGateEstimate2752 and HeavyDateCosts2752.csv at
`bramcohen/astra-w20-census` `756a6b068` give the 408-date breakdown.
At 52,000 emissions per second two passes take about 28,523 seconds
for the direct count or 15,407 seconds for 400,584,212 packed emissions.
Both threaten the H3 allocation. At one KiB retained per emission the
largest shared group would require about 18.16 GiB. Bytes per emission
and measured peak remain unknown. For the heavy size estimate,
14,466,734 bytes is a filename inventory, with 14,623,406 bytes in
the proposed scenario before wiring. Neither is a closure measurement.

SignerCensusEstimates2752 at `bramcohen/w2-a5-census` `7d9904a83`
reports 15,018,450 incremental present bytes against its SecurityClose2752
graph. This projection uses different cuts from S. The isolated signer
sample contains 596 timed modules totaling 24,644.02 serial seconds and
606 RSS observations with a maximum of 7,747,715,072 bytes. Its 4,628
present modules include shared dependencies. The time comparison flags
a risk to the overall gate and cannot measure incremental signer cost.
The signer and separate file-set figures replace the corresponding
partial family views in the census. Do not add them to S or C.

The nine-load H3 alternative in HeavyNineLoads2752 at
`bramcohen/astra-w20-census` `59a32bb43` reduces 408 dates to 72
conditional on the extension argument. Two passes over about 70.14
million runs take 2,698–7,383 seconds at the same proxy rates.
The largest group at one KiB per run needs 9.14 GiB before overhead.
The shared inventory plus wiring is 1,539,521 + 27,648 = 1,567,169
bytes before new proofs. Both the 4,000 s and 10 GiB tests remain open.

For each of the 44 aligned applications, model zero separate source
bytes, process launches and standalone process memory under S.
ProductScalarStore2752 at `6263f64d0` proves tables_of_receipts_store
once for arbitrary indices, using the three projections of the same
bounds. Charge that module once in the residual bucket. Reduction
inside shared modules can still cost time and memory for individual
indices. Keep the allocations until a build measures the shared work.

The revised cuts in HeavyLoadCuts2752 at `443b9f86d` give 59,241,594
runs or 4,282,651 blocks with the same wiring estimate. The earlier estimate
uses this scenario. At the two proxy rates it gives 2,279–6,236 s
for two passes and at one KiB per run it gives a 6.86 GiB largest
group. This remains conditional on proving the extension and checking
the endpoints. For the Product sample see [Product work](ProductWork2752.md).

## Supplementary sample R

Run [ResourceSamples2752.py](scripts/ResourceSamples2752.py) with the
queue builds directory as its one argument. The report SHA256 is
`10ba0adf26583b15b61fe37f3e2a1b38dc64d218af25aa67be700642b8ec13e3`.
The script pins three jobs and each source revision. Its group numbers
are the suffixes after 10.7, 11.5 or 12.5. The filenames are disjoint
within R. They can overlap S, C, other workers' inventories and the
Heavy donor set. Do not add the samples to any parent totals.

R counts source bytes under the given prefixes. For timing and RSS
it additionally requires the queued source file to match the Git blob
by SHA256. Use the minimum single reported real time per module with
an olean and no logged error. Use maximum reported resident bytes
including failed attempts. Each fraction is covered modules divided
by candidate modules. A missing sample gives no estimate. Matching
source does not establish equal dependencies or build conditions.

The reader and signer prefixes are partial inventories. The retained
direct bucket includes Retained front infrastructure. The walk bucket
includes Source. For the interior split, use BandSieve as the first
profile proxy, the other main Interior sources as the transition
proxy, and History and Param on the separate history branch as the
remaining proxy. For late use LateDirect, ChainLateProof and LateProduct,
then the port and fold. These filename proxies can include unused
proofs. The family splits reproduce the three LowBillDimensions2752
byte totals. Keep existing S or C measurements in preference to R.

R finds 849.31 s for 11 load-6 modules outside the guard bundle.
Their maximum of 11,711,283,200 bytes exceeds the proposed per-process
target. At load 10 the StepG bundles alone take 673.19 and 660.48 s.
Even 20 of the 90 candidate physical reader files take 771.87 s,
above their 490 s allocation.

For H1 and H2 use the sweep and front estimates in HeavyGateEstimate2752
at `756a6b068` and HeavyResourceChecks2752. Use the Heavy donor bucket
jointly for H2m and H3. HeavyProjectedLoads2752 at `9f80de08f` gives
the current H3 scenario, with 891–2,438 s at 52,000–19,000 runs/s and
3.59 GiB at one KiB per run. At 4,200 runs/s it would take 11,028 s.
The earlier wiring allowance excludes new masks and proofs.

The interior memory scenario in LowBillDimensions2752 assumes 128
bytes per coefficient for the largest dense shard. For late, the
five pooled times in [LateDirectRateCache](LateDirectRateCache.md)
sum to 2,489.11 s before the opening and other work. The peak sample
and all these estimates still need confirmation on the integrated run.

The ledger now uses HeavyLeanPlan2752 at `9b010da33` for H3.
Adding 400 s per pass for setup gives 1,691–3,238 s in the two
projected scenarios, leaving 762 s in the slower one. The plan
allocates 434,176 additional bytes for 2,001,345 total across 34
modules. The 3.59 GiB payload still excludes process overhead.

ReaderPhysicalEstimate2752 at `bramcohen/astra-w19-supplier` `95cbbf0fd`
reproduces group 3.1. All 20 timed files belong to SignMenu. The
other 17 SignMenu and all 53 Reader files lack timings in this sample.
The measured subset has a 388.35 s dependency path at those durations.

### Physical reader and signer menu ownership

Worker astra-w19 owns both parts of group 3.1 pending deduplication by
packaged path. Charge the shared allocation of 512 KiB and 490 serial
seconds once. Both parts reuse the same 10 GiB per-process limit.

| Group | Files | Bytes | Timed | Serial seconds | Peak RSS in bytes |
|---|---:|---:|---:|---:|---:|
| 3.1.1 SignMenu | 37 | 256,035 | 20 | 771.87 | 6,438,633,472 |
| 3.1.2 ReaderPhysical, ReaderOwner, ReaderMenu | 53 | 214,506 | 0 | unknown | unknown |
| Joint inventory | 90 | 470,541 | 20 | 771.87 sampled | 6,438,633,472 sampled |

The inventory leaves 53,747 bytes. The timed subset alone exceeds the
joint allocation by 281.87 s. Any signer inventory containing these
same modules must drop that overlap before combining costs. Reachability
and the remaining timings require the integrated manifest.
