import Uniform2754OutsideTripleEdgeFast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
set_option maxHeartbeats 19000000
set_option maxRecDepth 24000

def limits (m : ℕ) : ℕ :=
  match m with
  | 7 => 292
  | 8 => 1002
  | 9 => 3593
  | 10 => 12932
  | 11 => 47580
  | _ => 0

theorem run7 : scan 10 6 7 0 0 = limits 7 := by decide +kernel
theorem run8 : scan 10 7 8 0 0 = limits 8 := by decide +kernel
theorem run9 : scan 10 8 9 0 0 = limits 9 := by decide +kernel
theorem run10 : scan 10 9 10 0 0 = limits 10 := by decide +kernel
theorem run10' : scan 11 9 10 0 0 = limits 10 := by decide +kernel
theorem run11 : scan 10 10 11 0 0 = limits 11 := by decide +kernel
theorem run11' : scan 11 10 11 0 0 = limits 11 := by decide +kernel
#print axioms run11'
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
