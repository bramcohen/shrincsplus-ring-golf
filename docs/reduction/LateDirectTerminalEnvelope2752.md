# RP-2. Closed form for the final LateDirect envelope

The terminal phase of `Bank.Run.charge` is an
affine choice with no predecessor terms. At b = 10
its value is the installed charge plus 12, rounded
up to a multiple of `unit n`. The own-page check
`test` and pooled check `testPool` both take the
terminal branch of their guard.

Write U = unit n. Every fine and pooled bill is an
integer multiple U·q since `Charges.book` selects a
minimum of such multiples. For 7 ≤ n ≤ 28, U is
at least 2^115. Hence the minimum acceptable
upper value is U·(q+1). This is also the exact
output of `charge` at b = 10. In code one may use
`charge 16 10 n bill 0 / unit n` to recover the
same number of ticks everywhere. The branch choice
for u has no effect on terminal `charge`.

## Rounding to the existing code

Let v be this number of ticks. For v < 4096 the
existing code represents v exactly. Otherwise set
s = floor(log₂ v) − 11. Then s ≥ 1 and
2048 · 2^s ≤ v < 4096 · 2^s. Take
m = ceil(v / 2^s), so 2048 ≤ m ≤ 4096. If m < 4096,
use code (s+1)·2048 + m − 2048. Its decoded value
is m·2^s ≥ v. If m = 4096, use (s+2)·2048,
whose value is 2048·2^(s+1) = m·2^s.
These cases describe outward rounding to the
least representable value on that piecewise
arithmetic grid. A load proof still checks the
decoded value with the existing `Pass` chain.

## Physical lookup and presence

Keep the 29 group headers, the directory, and the
billing tables. A retained cell in group g at row
offset r takes its state from directory row
`field g 0 + r`. The bit i selects the corresponding
fine bill. Pooled cells take their corresponding
pooled bill and exist for all k ≤ n. A fine row
with an absent lane must still produce none.

An exact replay over the 22 checked input files
found the following missing lanes inside the
stored group ranges.

- Age 2 has both lanes absent.
- Age 1 has z = 4 and k+x+z < n, with either
  (k,x) = (0,3) or 4 ≤ k+x ≤ 5. There is also
  the false lane at n = 7, (k,x,z) = (0,3,4).
- Age 3 has k = 0, x = 1, and all three tags
  are equal to 2 on a nonzero component and 0
  on a zero component. The row has either
  y+z = 4 at n ≥ 11 or y+z = 5 at n ≥ 14.

Checking the condition separately for both bits
reproduced the 14,505 absent lanes. Exact integer
replay recovered all 46,731 present fine codes and
all 814 present pooled codes. The presence formula
is an equality on the installed frame ranges.
Its use on other frames requires a separate check.

A direct reader can compute one lane at a time
and avoid constructing a 256-slot packed word
at each lookup. Reserve header bit 1044 to select
this reader, since 29 groups of 36 bits use exactly
the lower 1044 bits. The existing header field
formula is unchanged for g < 29. In direct mode
the fine reader is indexed by g and r, with r
encoded in the low 12 bits of the argument. The
pool reader is indexed by 2k+i. Use the existing
packed access for the other frames.

The first Lean replacement can be tested on a
single degree n. Keep the original downstream
`PagePass` and root checks so every consumer
checks the regenerated data. Python equality
supports the pilot but provides no Lean premise.
The tests use the original installed charges,
rounding, spans, and final claim.
