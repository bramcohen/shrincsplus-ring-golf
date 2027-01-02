# A last-level shared prefix cannot stop at unchanged Ready

Fix the actual shared scan at level 14, with cut time `c` and stratum
`s`. At time `a = c + 13` the global execution is unfinished at the
reply to that scan. This follows by splitting the evaluated execution
at `c` and using the twelve ordinary instructions and one hash of
`LogCap.call`. The exact initial route from that reply reaches the
actual HT2 request with its tables, without further queries. The HT2
builder supplies at least thirteen more scan-free instructions, by the
same counted builder argument used for HT0 and HT1. The overlap lemma
therefore excludes Ready at all `c < r` up through the HT2 request.
At `r = c`, `not_ready_succ` excludes a Ready for the next scan index.

Use the concrete last-level HT stop window from that request. A miss
is already a stopping candidate, with the inactive level 15 and
physical rejection PC. A pass preserves the original `ScanAt`, selection,
decoded state, and tables in its `Following`. If the layer is the target
stratum, this is `StageEnd`. Otherwise take the next HT window with the
same witnesses. For stratum 2 use only the HT2 window. For stratum 1
continue to HT1 on a pass. For stratum 0 continue through both HT1 and
HT0 as needed. Each new window starts at the exact endpoint of the
previous one. Splitting the range at that time combines the exclusions
without any gap, including the handoff itself.

The resulting `b` satisfies `c ≤ b` and `hitAt s i 14 x b`. In the
successful branch this is the exact `StageEnd` reconstructed from the
preserved `ScanAt`, selection, `Following`, and tables. In the rejection
branch it is the advanced cut at level 15. By the minimum defining
`prefTime`, `c ≤ prefTime ≤ b`. The combined exclusion therefore
rules out unchanged-level Ready at `prefTime`. The `hitAt` specification
then classifies the actual least endpoint as the desired StageEnd,
rejection, or a closed execution. In particular, an unchanged-level or
advanced-level cut at this last level can only be a rejection once the
unchanged Ready branch is excluded. This proves the initial prerequisite
for the later HT stops; the Owner stop still has its own trace problem.
