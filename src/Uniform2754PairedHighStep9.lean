import Uniform2754PairedHighSlabSoundProto
import Uniform2754PairedHighGen
namespace Alias29.PairLite.Tape.P2Kernel
set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

private theorem joinWindow9 {g : Nat → Nat → Nat} {z lo a b f : Nat}
    (left : runHit g z lo a f = true) (right : runHit g z (lo+a) b f = true) :
    runHit g z lo (a+b) f = true := by
  unfold runHit at left right ⊢
  apply List.all_eq_true.mpr
  intro i hi
  have bound := List.mem_range.mp hi
  by_cases h : i < a
  · exact List.all_eq_true.mp left i (List.mem_range.mpr h)
  · have off : i-a < b := by omega
    have same : lo+a+(i-a) = lo+i := by omega
    simpa only [same] using List.all_eq_true.mp right (i-a) (List.mem_range.mpr off)

theorem s9k0f0 : runHit stage9 z9 0 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 0 6 0 = true)
theorem s9k0f1 : runHit stage9 z9 0 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 0 6 1 = true)
theorem s9k0f2 : runHit stage9 z9 0 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 0 6 2 = true)
theorem s9k6f0 : runHit stage9 z9 6 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 6 6 0 = true)
theorem s9k6f1 : runHit stage9 z9 6 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 6 6 1 = true)
theorem s9k6f2 : runHit stage9 z9 6 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 6 6 2 = true)
theorem s9k12f0 : runHit stage9 z9 12 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 12 6 0 = true)
theorem s9k12f1 : runHit stage9 z9 12 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 12 6 1 = true)
theorem s9k12f2 : runHit stage9 z9 12 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 12 6 2 = true)
theorem s9k18f0 : runHit stage9 z9 18 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 18 6 0 = true)
theorem s9k18f1 : runHit stage9 z9 18 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 18 6 1 = true)
theorem s9k18f2 : runHit stage9 z9 18 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 18 6 2 = true)
private theorem s9k24f0Part0 : runHit stage9 z9 24 5 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 24 5 0 = true)
private theorem s9k24f0Part1 : runHit stage9 z9 29 4 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 29 4 0 = true)
theorem s9k24f0 : runHit stage9 z9 24 9 0 = true :=
  joinWindow9 (a := 5) (b := 4) s9k24f0Part0 s9k24f0Part1
private theorem s9k24f1Part0 : runHit stage9 z9 24 5 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 24 5 1 = true)
private theorem s9k24f1Part1 : runHit stage9 z9 29 4 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 29 4 1 = true)
theorem s9k24f1 : runHit stage9 z9 24 9 1 = true :=
  joinWindow9 (a := 5) (b := 4) s9k24f1Part0 s9k24f1Part1
private theorem s9k24f2Part0 : runHit stage9 z9 24 5 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 24 5 2 = true)
private theorem s9k24f2Part1 : runHit stage9 z9 29 4 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 29 4 2 = true)
theorem s9k24f2 : runHit stage9 z9 24 9 2 = true :=
  joinWindow9 (a := 5) (b := 4) s9k24f2Part0 s9k24f2Part1
private theorem s9k33f0Part0 : runHit stage9 z9 33 5 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 33 5 0 = true)
private theorem s9k33f0Part1 : runHit stage9 z9 38 4 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 38 4 0 = true)
theorem s9k33f0 : runHit stage9 z9 33 9 0 = true :=
  joinWindow9 (a := 5) (b := 4) s9k33f0Part0 s9k33f0Part1
private theorem s9k33f1Part0 : runHit stage9 z9 33 5 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 33 5 1 = true)
private theorem s9k33f1Part1 : runHit stage9 z9 38 4 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 38 4 1 = true)
theorem s9k33f1 : runHit stage9 z9 33 9 1 = true :=
  joinWindow9 (a := 5) (b := 4) s9k33f1Part0 s9k33f1Part1
private theorem s9k33f2Part0 : runHit stage9 z9 33 5 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 33 5 2 = true)
private theorem s9k33f2Part1 : runHit stage9 z9 38 4 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 38 4 2 = true)
theorem s9k33f2 : runHit stage9 z9 33 9 2 = true :=
  joinWindow9 (a := 5) (b := 4) s9k33f2Part0 s9k33f2Part1
private theorem s9k42f0Part0 : runHit stage9 z9 42 5 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 42 5 0 = true)
private theorem s9k42f0Part1 : runHit stage9 z9 47 5 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 47 5 0 = true)
private theorem s9k42f0Part2 : runHit stage9 z9 52 4 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 52 4 0 = true)
theorem s9k42f0 : runHit stage9 z9 42 14 0 = true :=
  joinWindow9 (a := 5) (b := 9) s9k42f0Part0 (joinWindow9 (a := 5) (b := 4) s9k42f0Part1 s9k42f0Part2)
private theorem s9k42f1Part0 : runHit stage9 z9 42 5 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 42 5 1 = true)
private theorem s9k42f1Part1 : runHit stage9 z9 47 5 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 47 5 1 = true)
private theorem s9k42f1Part2 : runHit stage9 z9 52 4 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 52 4 1 = true)
theorem s9k42f1 : runHit stage9 z9 42 14 1 = true :=
  joinWindow9 (a := 5) (b := 9) s9k42f1Part0 (joinWindow9 (a := 5) (b := 4) s9k42f1Part1 s9k42f1Part2)
private theorem s9k42f2Part0 : runHit stage9 z9 42 5 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 42 5 2 = true)
private theorem s9k42f2Part1 : runHit stage9 z9 47 5 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 47 5 2 = true)
private theorem s9k42f2Part2 : runHit stage9 z9 52 4 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 52 4 2 = true)
theorem s9k42f2 : runHit stage9 z9 42 14 2 = true :=
  joinWindow9 (a := 5) (b := 9) s9k42f2Part0 (joinWindow9 (a := 5) (b := 4) s9k42f2Part1 s9k42f2Part2)
private theorem s9k56f0Part0 : runHit stage9 z9 56 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 56 6 0 = true)
private theorem s9k56f0Part1 : runHit stage9 z9 62 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 62 6 0 = true)
private theorem s9k56f0Part2 : runHit stage9 z9 68 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 68 6 0 = true)
theorem s9k56f0 : runHit stage9 z9 56 18 0 = true :=
  joinWindow9 (a := 6) (b := 12) s9k56f0Part0 (joinWindow9 (a := 6) (b := 6) s9k56f0Part1 s9k56f0Part2)
private theorem s9k56f1Part0 : runHit stage9 z9 56 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 56 6 1 = true)
private theorem s9k56f1Part1 : runHit stage9 z9 62 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 62 6 1 = true)
private theorem s9k56f1Part2 : runHit stage9 z9 68 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 68 6 1 = true)
theorem s9k56f1 : runHit stage9 z9 56 18 1 = true :=
  joinWindow9 (a := 6) (b := 12) s9k56f1Part0 (joinWindow9 (a := 6) (b := 6) s9k56f1Part1 s9k56f1Part2)
private theorem s9k56f2Part0 : runHit stage9 z9 56 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 56 6 2 = true)
private theorem s9k56f2Part1 : runHit stage9 z9 62 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 62 6 2 = true)
private theorem s9k56f2Part2 : runHit stage9 z9 68 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 16 9 73 (expand w10) z9 68 6 2 = true)
theorem s9k56f2 : runHit stage9 z9 56 18 2 = true :=
  joinWindow9 (a := 6) (b := 12) s9k56f2Part0 (joinWindow9 (a := 6) (b := 6) s9k56f2Part1 s9k56f2Part2)
#print axioms s9k56f2
end Alias29.PairLite.Tape.P2Kernel
