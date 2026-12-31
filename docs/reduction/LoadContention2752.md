# Linux import contention control

Use this development control on the isolated Linux queue worker.
It measures startup through exit for one file containing only
`import Mathlib`. Run no other benchmark concurrently. Keep the trusted
project and dependency cache fixed. Use a dedicated cgroup v2 unit as
an unprivileged worker with a 24 GiB memory ceiling, zero swap, a
finite timeout and all 12 guest CPUs available. Run from the trusted
project root with the project Lean environment. Stream
[the script](scripts/LoadContention2752.py) to
`lake env python3 -I -B -` and retain stdout as JSON Lines and stderr
separately. The script reads the manifest, checks the cgroup limits,
uses one thread per Lean process and monitors each child's RSS.
It writes no Lean artifacts. The self-test uses sleep without Lean.

One untimed-for-summary warm-up precedes three waves at each of
1, 4, 8 and 12 simultaneous processes. Each child signals readiness
and blocks on a common pipe until the parent closes the write end.
Elapsed seconds run from release to observed completion, including
exec and exit. Polling resolution is about 10 ms plus scheduler delay.
The process records include CPU, Linux peak RSS in KiB, page faults
and exit status. The unit memory peak is cumulative and includes
shared pages. Do not add per-process RSS to estimate that peak.

Expect one environment, 13 start, 76 process, 13 wave and four summary
records. Excluding warm-up, counts are 3, 12, 24 and 36. Check every
exit, available CPU quota, fault counts, pressure and memory events.
Treat any failed wave, timeout, resource kill or missing summary as
an incomplete trial. Preserve failures.

Let B(n) be median batch wall across the three repetitions. Throughput
is n/B(n), speedup is nB(1)/B(n) and efficiency is B(1)/B(n). Flat
B(n) suggests proportional throughput. B(n) proportional to n suggests
saturation. Compare all repetitions for drift before choosing a worker
count. Different cache, toolchain, filesystem or architecture can also
change timings. The result covers only import-heavy work. The clean
[packed verifier run](PackedRun2752.md) still requires the two-CPU
affinity mask and the full comparator.

W17.PK8 · stage 2 · astra-w17 · control design and synthetic launcher
test · 0 μG, 0 production B, 0 measured seconds saved.
