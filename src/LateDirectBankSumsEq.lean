import LateDirectBankPool
import LateDirectBankSums

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
open _root_.Uniform2754.LateProduct.Fast.Bank
set_option maxHeartbeats 2600000
set_option maxRecDepth 20000

theorem scan_eq : Sums.scan = Gather.scan := by
  funext f n
  induction n with
  | zero => rfl
  | succ n ih => rw [Sums.scan, Gather.scan, ih]

theorem wrap_eq : Sums.wrap = Gather.wrap := by
  funext f xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨c,x,y,z,w⟩ := a
    rw [Sums.wrap, Gather.wrap, ih]

theorem rate_eq : Sums.rate = combined := by
  funext f k d i o s
  simp only [Sums.rate, combined, Sums.boundPair, Gather.boundPair,
    Sums.fast, Gather.fast, Sums.points, Gather.points, scan_eq, wrap_eq]
  rfl


theorem test_eq : Sums.test = poolColumn := by
  funext T f d i o
  simp only [Sums.test, poolColumn, rate_eq]

end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Lookup
