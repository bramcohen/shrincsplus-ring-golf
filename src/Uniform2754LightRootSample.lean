import Uniform2754LightRootScan

/-! UNTESTED. The sample of the initial occupancy on the root rows `g = G = 0` in closed form: `Flow.aged` is
`foldAge .. large`, which `foldAge_start_scan` collapses (radix `large`), so
`sample start .. k i 0 F 0 m = (part 1024 (start .. k i 0 0 F 0 0 * (a + b*large)^(q-(k+i))) m + (d-1)) / d`
with `d = a^(q-(k+i+0))`. No `sorry`. -/
namespace WarmCore.Intake.Flow
open Token

theorem sample_start_root (r : Nat → Nat → Nat → Nat) (u q early late a b k i F m : Nat) :
    sample (start r u q early late) q a b k i 0 F 0 m =
      (Bits.part 1024 (start r u q early late k i 0 0 F 0 0 * (a + b*large)^(q-(k+i))) m +
        (a^(q-(k+i+0)) - 1)) / a^(q-(k+i+0)) := by
  simp only [sample, aged, memo_eq]
  rw [foldAge_start_scan]

#print axioms sample_start_root
end WarmCore.Intake.Flow
