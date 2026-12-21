import Uniform2754OrderedFullCost
import Uniform2754OrderedShortMenu
import Uniform2754OrderedEffective
namespace Uniform2754.PriceBridge.OrderedReserve
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry
open Ordinary2754.Triple.Repair.Lag.Physical.Late
open Ordered.Census Paired.Forest.Single Paired.Forest.Single.Prefix
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Uniform2754.OrderedMenu
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {k : Fin 3} {n : ℕ} {p : Fin 44} {m : Fin 9}

theorem high_ordered (hc : Link.Cell k (n-1) p.val m) (ho : ¬ proj k n p.val m) :
    ordered p m := by
  have hn := (cell_range hc).1
  have hs := unprojected_size_le size_coverage_holds hc (by
    rw [show n-1+1=n by omega]; exact ho)
  unfold maxSize at hs
  unfold ordered
  split_ifs at * <;> omega

theorem high_grid (hc : Link.Cell k (n-1) p.val m) (ho : ¬ proj k n p.val m)
    (lo : 32 ≤ p.val) (hi : p.val < 36)
    {K : Type} [DecidableEq K] (tag : Paired.Status → K)
    (Q : ℕ → Paired.Scalar)
    (rows : Mixed.Fine.GridRows (Event.width k) n 8 Q)
    (last : ∀ i j (g : Fin n → Paired.Status) w, Mixed.Tracks 8 g w → Mixed.FullTag 8 g w →
      Native.last 8 (p.val-32) (Event.width k) (effectiveQuote k p (m.val+3) tag) i j g ≤
      Q 8 i j w) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n p.val m ≤ Load.unitCap k * Paired.starting (Event.width k) n false (Q 0) := by
  have hn := (cell_range hc).1
  have eq : 4*(8 : Fin 11).val+(p.val-32)=p.val := by change 32+_=p.val;omega
  have pay := paidEffective (k:=k) (n:=n) lo hi (high_ordered hc ho) tag
  refine Mixed.Fine.fullNativeCost (by omega) (by omega : p.val-32 < 4) ?_
    _ (fun _ => effectiveQuoteNN ..) pay Q rows last
  rw [eq]
  exact fun _ _ e => e.1.1

#print axioms high_grid
end
end Uniform2754.PriceBridge.OrderedReserve
