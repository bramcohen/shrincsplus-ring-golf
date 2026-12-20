import Uniform2754LateWeightedEndpointFit
import Uniform2754LateWeightedLateFit

/-! The two projected ledger entries use the actual census as mass. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

open OrbitLimits.Suffix.AnyCut.Forest.Physical (span)
open OrbitLimits.Suffix.AnyCut.Forest.Physical.Link
open scoped Classical
namespace Billing

def high (k : Fin 3) (n j sz ticks : ℕ) : Prop :=
  ∀ (hn : 0 < n) (hj : j < 44),
    reviewProjected (cellWeight k (n-1) j)
      (fun d => total (grid n) (census k hn hj) k n j d / 2) n j sz ≤ (ticks:ℚ) / 2^20

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical in
def late (j : Fin 44) (k : Fin 3) (i : Fin 28) (ticks : ℕ) : Prop :=
  Late.scale k i * ∑ m : Fin 9, (if Late.ordered j m then 0 else
    projectedBill (i.val+1) j.val (span j.val) m
      (total (grid (i.val+1)) (census k (Nat.succ_pos i.val) j.isLt) k (i.val+1) j.val)) ≤
    (ticks:ℚ)

end Billing
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
