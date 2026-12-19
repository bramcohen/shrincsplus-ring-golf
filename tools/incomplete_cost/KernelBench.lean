/-
Kernel throughput benchmark used to size a kernel-evaluated block-fold step (not part of the
proof closure; it is not in src/ and no module imports it).  One rounded-up 50-bit multiply-add
per term, 1,000 terms per row, 200 rows, checked by `decide +kernel`.  Compile it alone with
`lean -j 1` under the pinned toolchain and record wall time and peak resident memory; change the
row count to see how both scale.
-/
import Mathlib.Tactic
/-- One rounded-up 50-bit multiply-add per index, `n` of them. -/
def rowSum (seed : ℕ) : ℕ → ℕ
  | 0 => 0
  | i + 1 => rowSum seed i + ((seed * (i + 1) % 1125899906842597) * ((seed + i) * 2654435761 % 1125899906842597) + 1125899906842623) / 1125899906842624
def allRows (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => allRows n j + rowSum (j + 12345) n % 1125899906842624
set_option maxRecDepth 100000 in
theorem bench : allRows 1000 200 ≤ 2 ^ 80 := by decide +kernel
