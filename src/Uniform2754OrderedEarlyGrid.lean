import Uniform2754OrderedStageBox
import Uniform2754OrderedGridNet
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch



open Paired.Forest.Single Paired.Forest.Single.Prefix

def uncharged (S : Schedule) (j : ℕ) (m : Fin 9) : Occurrence :=
  fun k n b y => physicalEvent k j m y b ∧
    ¬ excluded k n (cuts j) (discard S k n j m) y b

theorem net_remaining (S : Schedule) {k : Fin 3} {e j : ℕ} {m : Fin 9}
    {R : ℚ}
    (cost : occurrenceCost (uncharged S j m) k (e+1) ≤ Load.unitCap k * R)
    (fit : Link.cellWeight k e j * Load.unitCap k * R ≤
      (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20) : net S k e j m := by
  refine net_of_piece ?_ fit
  rw [targetCost] at cost
  exact (splitPiece k (e+1) j m (cuts j) (discard S k (e+1) j m)).le.trans
    (add_le_add cost le_rfl)

def EarlyFit (S : Schedule) (k : Fin 3) (e j : ℕ) (m : Fin 9) : Prop :=
  ∃ (b : Fin 11) (c : ℕ) (V : (Fin (e+1) → Paired.Status) → ℚ) (Q : ℕ → Paired.Scalar),
    4*b.val+c=j ∧ c<4 ∧ (∀ g, 0 ≤ V g) ∧
    Native.Paid k (e+1) b c (uncharged S j m) V ∧
    Mixed.Fine.GridRows (Event.width k) (e+1) b Q ∧
    (∀ i l g w, Mixed.Tracks b.val g w → Mixed.FullTag b.val g w →
      Native.last b c (Event.width k) V i l g ≤ Q b.val i l w) ∧
    Link.cellWeight k e j * Load.unitCap k * Paired.starting (Event.width k) (e+1) false (Q 0) ≤
      (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20

theorem early_grid_net {S : Schedule} {k : Fin 3} {e j : ℕ} {m : Fin 9}
    (h : EarlyFit S k e j m) : net S k e j m := by
  obtain ⟨b,c,V,Q,rfl,hc,nn,pay,rows,last,fit⟩ := h
  refine net_remaining S (Mixed.Fine.fullNativeCost (Nat.succ_pos _) hc ?_ V nn pay Q rows last) fit
  exact fun _ _ ev => ev.1.1.1

#print axioms early_grid_net
end
end Uniform2754.PriceBridge.OrderedReserve
