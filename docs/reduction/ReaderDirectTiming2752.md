# PairedHighDirect timing before splitting

Base e2ef9d410. The Int3i job at 07cc29e1 stopped Direct after
3,600.09 seconds. Its log does not distinguish the two eval% commands.

## Terminal cost under strict evaluation

The fold calls g11 at flag 1, index 0. Here memo and canon pass through
the arguments to fastFinish with w true, q = 73, k = 0. The multiplier
is 2048². The list broadRates 73 is 16 followed by broadList 73 2,
of length 74 in total. Each fastEnd call on a cons uses both recursive
calls on the tail. The canon wrapper case splits on a natural and
applies its callback once. It does not store results. Even at r = 4
both branches still run in the ordinary strict execution tree.
Thus the leaf count satisfies C(0) = 1, C(n+1) = 2 C(n), hence C(74)
is 2^74. Even a hypothetical billion leaves per second would take over
590,000 years for that one slot. Splitting by slot leaves this obstruction.
MediumGen at q = 50 likewise has a 2^51 leaf slot.

## Already present words

Extract the hex digits after `def z11` and `def z10` in the recovered
Kernel and compare respectively to Uniform2754PairedHighTerminal and
Uniform2754PairedHighProbe. Both comparisons are exact. The latter
imports Fast which imports Terminal. Neither needs Direct. The two
public definitions in Alias29.PairLite.Tape.P2Kernel can refer to
`Alias29.PairLite.Tape.P2.z11` and `Alias29.PairLite.Tape.P2.z10`
respectively, retaining their Nat types. This would reproduce the
literal inputs of the original kernel. All downstream checks stay in
place, including terminalHit and the checks on g10.

Int3i measured Terminal 36.33 s, Fast 44.13 s and Probe 49.65 s real.
With these artifacts available, allow roughly 10–60 s per module for
import and simple definitions in this environment. Neither alias needs
word evaluation. This is an estimate, not a measured build or a bound.
No speedup is counted until a queued check succeeds.
