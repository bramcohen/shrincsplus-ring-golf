import Uniform2754PairedHighRunHitAppend

namespace Alias29.PairLite.Tape.P2Kernel.Step9FullBisect

set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

private theorem s9k0f0Left : runHit stage9 z9 0 3 0 = true := by decide +kernel
private theorem s9k0f0Right : runHit stage9 z9 3 3 0 = true := by decide +kernel
theorem s9k0f0 : runHit stage9 z9 0 6 0 = true :=
  runHitAppend stage9 z9 0 3 3 0 s9k0f0Left s9k0f0Right

private theorem s9k0f1Left : runHit stage9 z9 0 3 1 = true := by decide +kernel
private theorem s9k0f1Right : runHit stage9 z9 3 3 1 = true := by decide +kernel
theorem s9k0f1 : runHit stage9 z9 0 6 1 = true :=
  runHitAppend stage9 z9 0 3 3 1 s9k0f1Left s9k0f1Right

private theorem s9k0f2Left : runHit stage9 z9 0 3 2 = true := by decide +kernel
private theorem s9k0f2Right : runHit stage9 z9 3 3 2 = true := by decide +kernel
theorem s9k0f2 : runHit stage9 z9 0 6 2 = true :=
  runHitAppend stage9 z9 0 3 3 2 s9k0f2Left s9k0f2Right

private theorem s9k6f0Left : runHit stage9 z9 6 3 0 = true := by decide +kernel
private theorem s9k6f0Right : runHit stage9 z9 9 3 0 = true := by decide +kernel
theorem s9k6f0 : runHit stage9 z9 6 6 0 = true :=
  runHitAppend stage9 z9 6 3 3 0 s9k6f0Left s9k6f0Right

private theorem s9k6f1Left : runHit stage9 z9 6 3 1 = true := by decide +kernel
private theorem s9k6f1Right : runHit stage9 z9 9 3 1 = true := by decide +kernel
theorem s9k6f1 : runHit stage9 z9 6 6 1 = true :=
  runHitAppend stage9 z9 6 3 3 1 s9k6f1Left s9k6f1Right

private theorem s9k6f2Left : runHit stage9 z9 6 3 2 = true := by decide +kernel
private theorem s9k6f2Right : runHit stage9 z9 9 3 2 = true := by decide +kernel
theorem s9k6f2 : runHit stage9 z9 6 6 2 = true :=
  runHitAppend stage9 z9 6 3 3 2 s9k6f2Left s9k6f2Right

private theorem s9k12f0Left : runHit stage9 z9 12 3 0 = true := by decide +kernel
private theorem s9k12f0Right : runHit stage9 z9 15 3 0 = true := by decide +kernel
theorem s9k12f0 : runHit stage9 z9 12 6 0 = true :=
  runHitAppend stage9 z9 12 3 3 0 s9k12f0Left s9k12f0Right

private theorem s9k12f1Left : runHit stage9 z9 12 3 1 = true := by decide +kernel
private theorem s9k12f1Right : runHit stage9 z9 15 3 1 = true := by decide +kernel
theorem s9k12f1 : runHit stage9 z9 12 6 1 = true :=
  runHitAppend stage9 z9 12 3 3 1 s9k12f1Left s9k12f1Right

private theorem s9k12f2Left : runHit stage9 z9 12 3 2 = true := by decide +kernel
private theorem s9k12f2Right : runHit stage9 z9 15 3 2 = true := by decide +kernel
theorem s9k12f2 : runHit stage9 z9 12 6 2 = true :=
  runHitAppend stage9 z9 12 3 3 2 s9k12f2Left s9k12f2Right

private theorem s9k18f0Left : runHit stage9 z9 18 3 0 = true := by decide +kernel
private theorem s9k18f0Right : runHit stage9 z9 21 3 0 = true := by decide +kernel
theorem s9k18f0 : runHit stage9 z9 18 6 0 = true :=
  runHitAppend stage9 z9 18 3 3 0 s9k18f0Left s9k18f0Right

private theorem s9k18f1Left : runHit stage9 z9 18 3 1 = true := by decide +kernel
private theorem s9k18f1Right : runHit stage9 z9 21 3 1 = true := by decide +kernel
theorem s9k18f1 : runHit stage9 z9 18 6 1 = true :=
  runHitAppend stage9 z9 18 3 3 1 s9k18f1Left s9k18f1Right

private theorem s9k18f2Left : runHit stage9 z9 18 3 2 = true := by decide +kernel
private theorem s9k18f2Right : runHit stage9 z9 21 3 2 = true := by decide +kernel
theorem s9k18f2 : runHit stage9 z9 18 6 2 = true :=
  runHitAppend stage9 z9 18 3 3 2 s9k18f2Left s9k18f2Right

private theorem s9k24f0Left : runHit stage9 z9 24 4 0 = true := by decide +kernel
private theorem s9k24f0Right : runHit stage9 z9 28 5 0 = true := by decide +kernel
theorem s9k24f0 : runHit stage9 z9 24 9 0 = true :=
  runHitAppend stage9 z9 24 4 5 0 s9k24f0Left s9k24f0Right

private theorem s9k24f1Left : runHit stage9 z9 24 4 1 = true := by decide +kernel
private theorem s9k24f1Right : runHit stage9 z9 28 5 1 = true := by decide +kernel
theorem s9k24f1 : runHit stage9 z9 24 9 1 = true :=
  runHitAppend stage9 z9 24 4 5 1 s9k24f1Left s9k24f1Right

private theorem s9k24f2Left : runHit stage9 z9 24 4 2 = true := by decide +kernel
private theorem s9k24f2Right : runHit stage9 z9 28 5 2 = true := by decide +kernel
theorem s9k24f2 : runHit stage9 z9 24 9 2 = true :=
  runHitAppend stage9 z9 24 4 5 2 s9k24f2Left s9k24f2Right

private theorem s9k33f0Left : runHit stage9 z9 33 4 0 = true := by decide +kernel
private theorem s9k33f0Right : runHit stage9 z9 37 5 0 = true := by decide +kernel
theorem s9k33f0 : runHit stage9 z9 33 9 0 = true :=
  runHitAppend stage9 z9 33 4 5 0 s9k33f0Left s9k33f0Right

private theorem s9k33f1Left : runHit stage9 z9 33 4 1 = true := by decide +kernel
private theorem s9k33f1Right : runHit stage9 z9 37 5 1 = true := by decide +kernel
theorem s9k33f1 : runHit stage9 z9 33 9 1 = true :=
  runHitAppend stage9 z9 33 4 5 1 s9k33f1Left s9k33f1Right

private theorem s9k33f2Left : runHit stage9 z9 33 4 2 = true := by decide +kernel
private theorem s9k33f2Right : runHit stage9 z9 37 5 2 = true := by decide +kernel
theorem s9k33f2 : runHit stage9 z9 33 9 2 = true :=
  runHitAppend stage9 z9 33 4 5 2 s9k33f2Left s9k33f2Right

private theorem s9k42f0Left : runHit stage9 z9 42 7 0 = true := by decide +kernel
private theorem s9k42f0Right : runHit stage9 z9 49 7 0 = true := by decide +kernel
theorem s9k42f0 : runHit stage9 z9 42 14 0 = true :=
  runHitAppend stage9 z9 42 7 7 0 s9k42f0Left s9k42f0Right

private theorem s9k42f1Left : runHit stage9 z9 42 7 1 = true := by decide +kernel
private theorem s9k42f1Right : runHit stage9 z9 49 7 1 = true := by decide +kernel
theorem s9k42f1 : runHit stage9 z9 42 14 1 = true :=
  runHitAppend stage9 z9 42 7 7 1 s9k42f1Left s9k42f1Right

private theorem s9k42f2Left : runHit stage9 z9 42 7 2 = true := by decide +kernel
private theorem s9k42f2Right : runHit stage9 z9 49 7 2 = true := by decide +kernel
theorem s9k42f2 : runHit stage9 z9 42 14 2 = true :=
  runHitAppend stage9 z9 42 7 7 2 s9k42f2Left s9k42f2Right

private theorem s9k56f0Left : runHit stage9 z9 56 9 0 = true := by decide +kernel
private theorem s9k56f0Right : runHit stage9 z9 65 9 0 = true := by decide +kernel
theorem s9k56f0 : runHit stage9 z9 56 18 0 = true :=
  runHitAppend stage9 z9 56 9 9 0 s9k56f0Left s9k56f0Right

private theorem s9k56f1Left : runHit stage9 z9 56 9 1 = true := by decide +kernel
private theorem s9k56f1Right : runHit stage9 z9 65 9 1 = true := by decide +kernel
theorem s9k56f1 : runHit stage9 z9 56 18 1 = true :=
  runHitAppend stage9 z9 56 9 9 1 s9k56f1Left s9k56f1Right

private theorem s9k56f2Left : runHit stage9 z9 56 9 2 = true := by decide +kernel
private theorem s9k56f2Right : runHit stage9 z9 65 9 2 = true := by decide +kernel
theorem s9k56f2 : runHit stage9 z9 56 18 2 = true :=
  runHitAppend stage9 z9 56 9 9 2 s9k56f2Left s9k56f2Right

#print axioms s9k0f0Left
#print axioms s9k0f0Right
#print axioms s9k0f0
#print axioms s9k0f1Left
#print axioms s9k0f1Right
#print axioms s9k0f1
#print axioms s9k0f2Left
#print axioms s9k0f2Right
#print axioms s9k0f2
#print axioms s9k6f0Left
#print axioms s9k6f0Right
#print axioms s9k6f0
#print axioms s9k6f1Left
#print axioms s9k6f1Right
#print axioms s9k6f1
#print axioms s9k6f2Left
#print axioms s9k6f2Right
#print axioms s9k6f2
#print axioms s9k12f0Left
#print axioms s9k12f0Right
#print axioms s9k12f0
#print axioms s9k12f1Left
#print axioms s9k12f1Right
#print axioms s9k12f1
#print axioms s9k12f2Left
#print axioms s9k12f2Right
#print axioms s9k12f2
#print axioms s9k18f0Left
#print axioms s9k18f0Right
#print axioms s9k18f0
#print axioms s9k18f1Left
#print axioms s9k18f1Right
#print axioms s9k18f1
#print axioms s9k18f2Left
#print axioms s9k18f2Right
#print axioms s9k18f2
#print axioms s9k24f0Left
#print axioms s9k24f0Right
#print axioms s9k24f0
#print axioms s9k24f1Left
#print axioms s9k24f1Right
#print axioms s9k24f1
#print axioms s9k24f2Left
#print axioms s9k24f2Right
#print axioms s9k24f2
#print axioms s9k33f0Left
#print axioms s9k33f0Right
#print axioms s9k33f0
#print axioms s9k33f1Left
#print axioms s9k33f1Right
#print axioms s9k33f1
#print axioms s9k33f2Left
#print axioms s9k33f2Right
#print axioms s9k33f2
#print axioms s9k42f0Left
#print axioms s9k42f0Right
#print axioms s9k42f0
#print axioms s9k42f1Left
#print axioms s9k42f1Right
#print axioms s9k42f1
#print axioms s9k42f2Left
#print axioms s9k42f2Right
#print axioms s9k42f2
#print axioms s9k56f0Left
#print axioms s9k56f0Right
#print axioms s9k56f0
#print axioms s9k56f1Left
#print axioms s9k56f1Right
#print axioms s9k56f1
#print axioms s9k56f2Left
#print axioms s9k56f2Right
#print axioms s9k56f2

end Alias29.PairLite.Tape.P2Kernel.Step9FullBisect
