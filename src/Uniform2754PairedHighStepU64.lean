import Uniform2754PairedHighSlabSoundProto
import Uniform2754PairedHighGen
namespace Alias29.PairLite.Tape.P2Kernel
set_option maxHeartbeats 260000000
set_option maxRecDepth 76000
set_option exponentiation.threshold 900000

private theorem joinWindowU64 {g : Nat → Nat → Nat} {z lo a b f : Nat}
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

theorem sU64k0f0 : runHit stageU64 zU64 0 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 0 6 0 = true)
theorem sU64k0f1 : runHit stageU64 zU64 0 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 0 6 1 = true)
theorem sU64k0f2 : runHit stageU64 zU64 0 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 0 6 2 = true)
theorem sU64k6f0 : runHit stageU64 zU64 6 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 6 6 0 = true)
theorem sU64k6f1 : runHit stageU64 zU64 6 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 6 6 1 = true)
theorem sU64k6f2 : runHit stageU64 zU64 6 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 6 6 2 = true)
theorem sU64k12f0 : runHit stageU64 zU64 12 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 12 6 0 = true)
theorem sU64k12f1 : runHit stageU64 zU64 12 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 12 6 1 = true)
theorem sU64k12f2 : runHit stageU64 zU64 12 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 12 6 2 = true)
theorem sU64k18f0 : runHit stageU64 zU64 18 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 18 6 0 = true)
theorem sU64k18f1 : runHit stageU64 zU64 18 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 18 6 1 = true)
theorem sU64k18f2 : runHit stageU64 zU64 18 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 18 6 2 = true)
private theorem sU64k24f0Part0 : runHit stageU64 zU64 24 5 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 24 5 0 = true)
private theorem sU64k24f0Part1 : runHit stageU64 zU64 29 4 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 29 4 0 = true)
theorem sU64k24f0 : runHit stageU64 zU64 24 9 0 = true :=
  joinWindowU64 (a := 5) (b := 4) sU64k24f0Part0 sU64k24f0Part1
private theorem sU64k24f1Part0 : runHit stageU64 zU64 24 5 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 24 5 1 = true)
private theorem sU64k24f1Part1 : runHit stageU64 zU64 29 4 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 29 4 1 = true)
theorem sU64k24f1 : runHit stageU64 zU64 24 9 1 = true :=
  joinWindowU64 (a := 5) (b := 4) sU64k24f1Part0 sU64k24f1Part1
private theorem sU64k24f2Part0 : runHit stageU64 zU64 24 5 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 24 5 2 = true)
private theorem sU64k24f2Part1 : runHit stageU64 zU64 29 4 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 29 4 2 = true)
theorem sU64k24f2 : runHit stageU64 zU64 24 9 2 = true :=
  joinWindowU64 (a := 5) (b := 4) sU64k24f2Part0 sU64k24f2Part1
private theorem sU64k33f0Part0 : runHit stageU64 zU64 33 5 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 33 5 0 = true)
private theorem sU64k33f0Part1 : runHit stageU64 zU64 38 4 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 38 4 0 = true)
theorem sU64k33f0 : runHit stageU64 zU64 33 9 0 = true :=
  joinWindowU64 (a := 5) (b := 4) sU64k33f0Part0 sU64k33f0Part1
private theorem sU64k33f1Part0 : runHit stageU64 zU64 33 5 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 33 5 1 = true)
private theorem sU64k33f1Part1 : runHit stageU64 zU64 38 4 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 38 4 1 = true)
theorem sU64k33f1 : runHit stageU64 zU64 33 9 1 = true :=
  joinWindowU64 (a := 5) (b := 4) sU64k33f1Part0 sU64k33f1Part1
private theorem sU64k33f2Part0 : runHit stageU64 zU64 33 5 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 33 5 2 = true)
private theorem sU64k33f2Part1 : runHit stageU64 zU64 38 4 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 38 4 2 = true)
theorem sU64k33f2 : runHit stageU64 zU64 33 9 2 = true :=
  joinWindowU64 (a := 5) (b := 4) sU64k33f2Part0 sU64k33f2Part1
private theorem sU64k42f0Part0 : runHit stageU64 zU64 42 5 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 42 5 0 = true)
private theorem sU64k42f0Part1 : runHit stageU64 zU64 47 5 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 47 5 0 = true)
private theorem sU64k42f0Part2 : runHit stageU64 zU64 52 4 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 52 4 0 = true)
theorem sU64k42f0 : runHit stageU64 zU64 42 14 0 = true :=
  joinWindowU64 (a := 5) (b := 9) sU64k42f0Part0 (joinWindowU64 (a := 5) (b := 4) sU64k42f0Part1 sU64k42f0Part2)
private theorem sU64k42f1Part0 : runHit stageU64 zU64 42 5 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 42 5 1 = true)
private theorem sU64k42f1Part1 : runHit stageU64 zU64 47 5 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 47 5 1 = true)
private theorem sU64k42f1Part2 : runHit stageU64 zU64 52 4 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 52 4 1 = true)
theorem sU64k42f1 : runHit stageU64 zU64 42 14 1 = true :=
  joinWindowU64 (a := 5) (b := 9) sU64k42f1Part0 (joinWindowU64 (a := 5) (b := 4) sU64k42f1Part1 sU64k42f1Part2)
private theorem sU64k42f2Part0 : runHit stageU64 zU64 42 5 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 42 5 2 = true)
private theorem sU64k42f2Part1 : runHit stageU64 zU64 47 5 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 47 5 2 = true)
private theorem sU64k42f2Part2 : runHit stageU64 zU64 52 4 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 52 4 2 = true)
theorem sU64k42f2 : runHit stageU64 zU64 42 14 2 = true :=
  joinWindowU64 (a := 5) (b := 9) sU64k42f2Part0 (joinWindowU64 (a := 5) (b := 4) sU64k42f2Part1 sU64k42f2Part2)
private theorem sU64k56f0Part0 : runHit stageU64 zU64 56 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 56 6 0 = true)
private theorem sU64k56f0Part1 : runHit stageU64 zU64 62 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 62 6 0 = true)
private theorem sU64k56f0Part2 : runHit stageU64 zU64 68 6 0 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 68 6 0 = true)
theorem sU64k56f0 : runHit stageU64 zU64 56 18 0 = true :=
  joinWindowU64 (a := 6) (b := 12) sU64k56f0Part0 (joinWindowU64 (a := 6) (b := 6) sU64k56f0Part1 sU64k56f0Part2)
private theorem sU64k56f1Part0 : runHit stageU64 zU64 56 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 56 6 1 = true)
private theorem sU64k56f1Part1 : runHit stageU64 zU64 62 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 62 6 1 = true)
private theorem sU64k56f1Part2 : runHit stageU64 zU64 68 6 1 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 68 6 1 = true)
theorem sU64k56f1 : runHit stageU64 zU64 56 18 1 = true :=
  joinWindowU64 (a := 6) (b := 12) sU64k56f1Part0 (joinWindowU64 (a := 6) (b := 6) sU64k56f1Part1 sU64k56f1Part2)
private theorem sU64k56f2Part0 : runHit stageU64 zU64 56 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 56 6 2 = true)
private theorem sU64k56f2Part1 : runHit stageU64 zU64 62 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 62 6 2 = true)
private theorem sU64k56f2Part2 : runHit stageU64 zU64 68 6 2 = true := runHit_of_scalarRunHit rfl (by decide +kernel : scalarRunHit 64 1 73 (expand w2) zU64 68 6 2 = true)
theorem sU64k56f2 : runHit stageU64 zU64 56 18 2 = true :=
  joinWindowU64 (a := 6) (b := 12) sU64k56f2Part0 (joinWindowU64 (a := 6) (b := 6) sU64k56f2Part1 sU64k56f2Part2)
#print axioms sU64k56f2
end Alias29.PairLite.Tape.P2Kernel
