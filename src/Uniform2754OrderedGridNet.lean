import Uniform2754OrderedNet
import Uniform2754OrderedHighGrid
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


def GridFit (k : Fin 3) (e : ℕ) (p : Fin 44) (m : Fin 9) : Prop :=
  ∃ (tag : Paired.Status → ℕ) (Q : ℕ → Paired.Scalar),
    Mixed.Fine.GridRows (Event.width k) (e+1) 8 Q ∧
    (∀ i j (g : Fin (e+1) → Paired.Status) w, Mixed.Tracks 8 g w → Mixed.FullTag 8 g w →
      Native.last 8 (p.val-32) (Event.width k) (effectiveQuote k p (m.val+3) tag) i j g ≤
        Q 8 i j w) ∧
    Link.cellWeight k e p.val * Load.unitCap k * Paired.starting (Event.width k) (e+1) false (Q 0) ≤
      (EndTable.endTicks k.val (e+1) p.val m.val : ℚ) / 2^20

theorem grid_net {e : ℕ} (S : Schedule)
    (hc : Link.Cell k e p.val m) (ho : ¬ proj k (e+1) p.val m)
    (lo : 32 ≤ p.val) (hi : p.val < 36) (fit : GridFit k e p m) :
    net S k e p.val m := by
  obtain ⟨tag,Q,rows,last,price⟩ := fit
  exact net_direct (high_grid (n:=e+1) hc ho lo hi tag Q rows last) price

theorem net_of_grid (S : Schedule)
    (early : ∀ k e j m, Link.Cell k e j m → ¬ proj k (e+1) j m → j < 32 → net S k e j m)
    (late : ∀ k e (p : Fin 44) m, Link.Cell k e p.val m → ¬ proj k (e+1) p.val m →
      32 ≤ p.val → p.val < 36 → GridFit k e p m) : NetPriced := by
  refine ⟨S,?_⟩
  intro k e j m hc ho
  by_cases h : j < 32
  · exact early k e j m hc ho h
  have hi : j < 36 := by
    rcases hc.1 with ⟨_,_,a⟩|⟨_,_,a⟩ <;> omega
  let p : Fin 44 := ⟨j,by omega⟩
  exact grid_net (p:=p) S hc ho (le_of_not_gt h) hi (late k e p m hc ho (le_of_not_gt h) hi)

#print axioms net_of_grid
end
end Uniform2754.PriceBridge.OrderedReserve
