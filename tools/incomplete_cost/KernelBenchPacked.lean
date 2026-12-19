/-
Kernel throughput benchmark for a lane-packed fold step (not part of the proof closure; it is not in
src/ and no module imports it).  Each step adds a 50-bit scalar, read from a packed literal, times a
shifted 45,000-bit vector (30 lanes of 1,500 bits) to an accumulator, checked by `decide +kernel`.
No Mathlib import.  Compile it alone with `lean -j 1` under the pinned toolchain and record wall time
and peak resident memory.  Measured on an Apple laptop, Lean 4.33.1: 20,000 steps 1.4 s / 1.2 GB,
100,000 steps 7.3 s / 4.6 GB, so about 14,000 packed steps per second and about 45 KB per step inside
one declaration.  The same loop with 1,024- to 16,384-bit numbers and no table read runs at about
33,000 steps per second, so the cost is per step, nearly independent of the width.
-/
def vec : Nat := (3 ^ 28000) % 2 ^ 45000
def scal : Nat := (7 ^ 30000) % 2 ^ 51200
def run (v : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | i + 1, acc => run v i ((acc + ((scal >>> (50 * (i % 1000))) % 2 ^ 50) * (v >>> (1500 * (i % 7)))) % 2 ^ 48000)
set_option maxRecDepth 1000000 in
theorem bench : run vec 100000 0 % 2 ≤ 1 := by decide +kernel
