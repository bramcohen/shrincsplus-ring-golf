# Retained raw fee recurrence and shared block words

Use [DonorScale](DonorScale2752.md) indexing. For rates only, map an
unrecognized endpoint to 33, replace j by min(j,35), then replace b by
false if j < 4. This preserves the fallback cases of rates. The donor
dispatcher has different fallbacks and must keep them.

For t < j the 89-bit field is max(P[t],P[t+1]) times 2^72, doubled
when P[t] is positive. At t = j the field is 2^88. For j < t < 36
read 87 bits with the multiplier index of DonorScale. This accounts
for the only 10,134 stored fees. For 36 ≤ t < 44 let n = 44−t and
r = max P[t+2..45] inclusive. The field is (P[t]+P[t+1]) times 2^72
plus the complete-tree fee.

Write p = r/65536. The one-level fee is r times 2^72. For n > 1
the old recurrence starts at v = 0 and iterates v ↦ p² + 2pv + v²/p
n times with p positive. Set v = p x. Then x ↦ p + 2px + x².
Represent x by a/d, starting at 0/65536. Update the numerator to
a² + (d/65536) r (2a+d) and square d. The denominator stays divisible
by 65536, hence the numerator is exact. Finish with ceil(2^72 r a/d).

```lean
def advance (r a d : Nat) := a*a + (d/65536)*r*(2*a+d)

theorem exact_step (r a d : Nat) (hd : 65536 ∣ d) :
    65536 * advance r a d = 65536*a*a + d*r*(2*a+d)

theorem stable (d : Nat) (hd : 65536 ∣ d) : 65536 ∣ d*d
```

Distribute and cancel 65536 against the exact quotient. Stability follows
by multiplying the divisibility witness by d.

Each of 612 active rows has 16 guard bits followed by nine 10-bit
dictionary indices. The first two 28-bit blocks together form the
constant 0x3c78f1e0000000. Positions two through ten refer to 969
distinct 28-bit blocks in first-occurrence order. Each index fits in
ten bits. The 68 rows per endpoint are indexed by j for j < 4 and by
2j−4+b otherwise. Keep existing front words unchanged.

Run scripts/RetainedFeeWord2752.py on src at 1b6c24256. All blocks,
guards and whole fee words agree, including the final eight slots.
With --emit the three hexadecimal lines have the following SHA-256
values excluding newlines.

| Data | B | SHA-256 |
|---|---:|---|
| Fees | 220415 | 6d21bd1b2014465699a0d4fc218595a3bcc685b0b1794229c7301747d0575de6 |
| Headers | 16218 | e9df254fc7684389b8242e7a6d0dfcb77704410192a0e11bd1df60622049f2c0 |
| Blocks | 6783 | ef3bbca88761093e69e5b4aa9f2397ff5054aba7c8a2cd69f06a9cd4bf33917b |

## Conditional size

From [LawRebuild](LawRebuild2752.md) keep 949,942 raw B after removing
the fourteen trees. Remove exactly the 694,227 bytes from def a1_0_0
up to theorem upper1_0_0 exclusive. Add 243,416 for these data and
two provisions of 32,768 B for arithmetic generation and rate dispatch.
This gives 564,667 B. Add 84,789 donor and 274,751 planned rank for
**924,207 B** versus 1,294,379. Together with Product at 2,075,150
the conditional total is 2,999,357 versus 3,006,219, leaving 6,862 B.
No budget transfer is assumed. Only an integrated source measurement
can decide this margin. Keep all action checks and the profile checks.
