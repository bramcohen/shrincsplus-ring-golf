# Measuring a packed submission on two CPUs

Record elapsed time from a single clean run of the full verifier.
The [scope comparison](ScopeBridge2752.md) explains why the integration
jobs cannot supply this number. Until the run succeeds, time remains
unmeasured. The full forecast exceeds the budget.

## Freeze the input

1. Record the candidate commit, the SHA256 of the exact submitted archive
   and the sorted path, byte count and digest of every file. Save the
   packer revision, module-to-file map, import graph, roots and packaging
   options, including which files use `debug.skipKernelTC`. Record the
   claim and challenge parameters. Verify that the intended entry point
   is Solution and that it reaches the complete candidate.
2. Run the trusted venue policy on that archive. Keep its result and
   counts for all entries including directories, largest file and total
   bytes. The limits are 1,000 entries, 8 MiB per file and 32 MiB total.
   A 954-helper layout leaves room for one directory and two required
   files at 957 entries. Check the real tree. If it fails policy, report
   the rejection. Any separate engineering benchmark must be labeled
   partial and cannot pass the gate.
3. Pin the trusted verifier, comparator, export tool, Lean, Lake,
   dependency manifest, OS image and architecture. Record machine
   model, available CPUs, memory, swap, other load and start UTC.
   The reference here is shrincs.golf `9b3b4adf9604fecedc9563a075b0fb69ca233d31`,
   verifier/verify.py lines 85–92 and 195–240. Recheck the actual pin at run time.

## Execute once in an isolated verifier job

On a Mac use a Linux guest with systemd and cgroup v2. The reference
guest has 12 vCPUs, 32 GiB RAM, no swap and no shared host directories.
The [Apple affinity API](https://developer.apple.com/library/archive/releasenotes/Performance/RN-AffinityAPI/)
provides scheduling hints. It cannot certify a two-CPU mask. The guest
pins guest CPU IDs, with no claim of physical core pinning on the host.
Record arm64 guest results separately from venue x86_64 results.

Use the trusted Linux verification entry point in the authorized
build infrastructure. Leave its sandbox, environment and limits intact.
The verifier chooses the first two CPUs of its allowed set. Record
the actual IDs. Confirm the effective affinity in the comparator and
sampled descendants via `Cpus_allowed_list` in proc status. Two Lake
jobs, two Lean threads or a 200% quota alone do not establish affinity.
Record the unit properties and read back the cgroup limits before
accepting any result.

| Control | Required value |
|---|---|
| CPUAffinity | Two allowed CPUs inherited by the unit's processes |
| MemoryMax and memory.max | 25,769,803,776 B across the unit |
| MemorySwapMax and memory.swap.max | 0 |
| RuntimeMaxSec | 36,000 s |
| TasksMax | 512 |
| KillMode | control-group |

Keep the trusted dependency cache. The verifier creates a new project
and removes candidate, Solution and Challenge artifacts, including
root files. Do not preload a candidate build or reuse exported files.
Archive the cache inventory and cleanup log. The verifier runs
`lake env comparator` with the trusted configuration in **one** unit.
Keep both builds, both exports, statement comparison, axiom checks
and one fresh kernel replay inside this interval. No second replay
charge or deduction for parallelism applies to measured wall time.

## Evidence and verdict

* Save the unit invocation ID, monotonic start and exit times, complete
  stdout and stderr, verifier JSON, comparator exit status and result,
  termination signal and timeout or OOM reason. Preserve failed trials.
* From outside the unit sample at least every two seconds. Log monotonic
  timestamps, phase markers, process IDs, parent IDs, names, affinity,
  user and system CPU, RSS and exit status where observable. Record
  cgroup cpu.stat, memory.current, memory.peak, memory.stat,
  memory.swap.current, memory.events and pids.current. Capture the
  final counters before the cgroup disappears. Report missing samples
  and distinguish sampled maxima from the kernel high-water mark.
  Summing process RSS double counts shared mappings.
* Report unit wall once. Split it into build, export, comparison and
  replay intervals only where log markers permit. Count gaps explicitly.
  If replay shares a region with other work, give the combined region
  and sampling interval. Distinguish outside setup and cancellation
  grace from the unit deadline. Keep per-file input digests, process
  times, cache status and peaks where available without changing the run.
* Report the archive digest, policy result, architecture, effective
  limits, wall, margin to 36,000 s, CPU totals, group peak, swap and
  verifier result together. Require verified status, normal comparator
  exit, success marker, no limit violation and complete evidence for
  a resource pass. Report a missing counter as unknown. A build-only
  run or a custom comparison of one module establishes no submission pass.

## Separate development queue experiment

The queue load throttle is independent of the venue gate. Compare
4, 6 and 8 machine-wide load slots on the same dependency snapshot
with only the queue operator changing the setting. Use at least eight
simultaneous launch opportunities. The current queue starts three
workers per job, so a single job cannot saturate even four slots.
Keep equal job counts, process limits and cache conditions. Use fresh
distinct wrapper names with identical imports and no proof body.
Verify matching import traces, successful builds and no wrapper cache
hits. Omit generated aggregate probes. Record background loaders,
free memory, memory pressure, swap changes and thermal conditions.
Avoid mixing arms with jobs retaining earlier settings.

Use 24 processes per arm, balanced across eight jobs. Repeat in reverse
order if available. For each process record the queue's slot wait and
held seconds separately, elapsed, user, system and peak RSS. The hold
ends at exit, 12 CPU seconds, 4 GiB RSS or 240 elapsed seconds,
whichever is observed first. Samples are rounded and include polling
delay. This is a load proxy. Report count, mean, median and nearest-rank
p95 held seconds, mean wait, total batch wall and successful loads per
minute for each arm. Check pressure, swap, failures and repeated waves
before preferring a faster arm. Free memory alone cannot establish
throughput. Never extrapolate this test to comparator replay.

W17.PK8 · stage 2 · astra-w17 · protocol only · 0 μG, 0 production B,
0 measured seconds saved.
