# Evidence for the heavy gates

Use [HeavyResourceChecks](HeavyResourceChecks2752.md) for the snapshot arithmetic and [HeavyLeanPlan](HeavyLeanPlan2752.md) for the two revised H3 schedules. This protocol separates identifying a valid measurement from obtaining one. Every 3.6 resource row remains at stage 2 until measured. Historical estimates for the 408 dates must stay separate from the proposed nine-group implementation.

## Inputs and source check

Require one assembled revision, one verifier configuration, one root and its full reachable file manifest. Retain the path, content hash, byte length, imports and ownership of each file. Use the queue for dependency checking. For each path p in the closure let owners(p) be the set of consumers reaching p. Charge a singleton to its owner and each larger set once to shared. Reject missing files and conflicts between versions. These classes partition the closure because every reachable path has a nonempty owner set and membership determines the class uniquely. Thus summing byte lengths over the classes gives the exact root size, regardless of the number of import paths.

Include directory and other entries in the verifier entry count by the gate's manifest convention. Test the 1000 entry limit, 8 MiB per file and 32 MiB total directly on that manifest. Reconcile the per-family results with the source ledger at 10.7.2. A packed table required to check a proof cannot be omitted from the manifest. The nominal H3 allowance of 2600 KiB has 661055 bytes left in the projected plan, before adjusting the shared allocation. This subtraction alone certifies no manifest.

## Elapsed check

Use the queue for the prescribed clean build and kernel replay. Require a success record for each required phase and an empty build cache at the agreed start. Key a measurement by revision, configuration, run, phase and invocation. Deduplicate repeated log references to a single invocation. Count genuinely repeated executions separately, including repeated common prefix evaluations. The disjoint owner argument applies to each charged invocation, so the sum of exclusive serial charges and shared charges equals the measured serial work. Do not sum parent and child timers covering the same work.

Within an H3 leaf, compare actual layer visit counts with 37, 10, 15, 10, 13, 10, 15, 10 in date order. This totals 120 per endpoint. Distinguish a single invocation of the common computation from several syntactically identical reductions. If instrumentation changes the root, use it for diagnosis only. Compare the fully assembled elapsed time from clean start through final replay with 36000 s. On two workers the union of busy intervals has length at most their sum, but that sum omits any periods with no worker active. Include those periods in elapsed time. Record CPU separately and report the serial allocation against 11.5.2.

## Memory check

Record the verifier's peak for the entire run and each module's peak with the same host and memory accounting. Require no swap and reject missing, killed or truncated samples. A peak for one process cannot upper-bound the simultaneous demands of two workers. With two workers, two 10 GiB process envelopes and 4 GiB for all other memory imply 24 GiB by pointwise addition and then taking the supremum. Shared pages charged to both process envelopes only weaken this upper bound. If the accounting omits mapped pages or other processes the argument needs a separate bound for the omissions. Compare measured peaks against 12.5.2 and the 24 GiB limit. Use the measured whole-run peak even when individual envelopes pass.

Any change of layout, splitting, packing, proof imports or verifier requires fresh measurements on the resulting artifact. Report unavailable evidence as unmeasured. This protocol supplies no positive verdict on the present root.
