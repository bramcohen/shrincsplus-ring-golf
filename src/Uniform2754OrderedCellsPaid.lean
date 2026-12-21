import Uniform2754OrderedLanePaid
import Uniform2754OrderedMaxPay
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


open _root_.Uniform2754.OrderedMenu

def EarlyRows (S : Schedule) (k : Fin 3) (e j : ℕ) (m : Fin 9) : Prop :=
  ∃ (b : Fin 11) (c : ℕ) (V : (Fin (e+1) → Paired.Status) → ℚ) (Q : ℕ → Paired.Scalar),
    4*b.val+c=j ∧ c<4 ∧ (∀ g, 0 ≤ V g) ∧
    invoiced S k (e+1) j (b.val+1) m V ∧
    Mixed.Fine.GridRows (Event.width k) (e+1) b Q ∧
    (∀ i l g w, Mixed.Tracks b.val g w → Mixed.FullTag b.val g w →
      Native.last b c (Event.width k) V i l g ≤ Q b.val i l w) ∧
    Link.cellWeight k e j * Load.unitCap k * Paired.starting (Event.width k) (e+1) false (Q 0) ≤
      (EndTable.endTicks k.val (e+1) j m.val : ℚ) / 2^20

def CellsPaid : Prop :=
  ∃ S : Schedule,
    (∀ k e j m, Link.Cell k e j m → ¬ proj k (e+1) j m → j < 32 → EarlyRows S k e j m) ∧
    (∀ k e (p : Fin 44) m, Link.Cell k e p.val m → ¬ proj k (e+1) p.val m →
      32 ≤ p.val → p.val < 36 → ∃ D : ℕ, 0 < D ∧
      Link.cellWeight k e p.val * Load.unitCap k * highValue k (e+1) p m D ≤
        (EndTable.endTicks k.val (e+1) p.val m.val : ℚ) / 2^20)

theorem net_from_cells (h : CellsPaid) : NetPriced := by
  obtain ⟨S,early,late⟩ := h
  refine net_of_grid S ?_ ?_
  · intro k e j m hc ho hj
    obtain ⟨b,c,V,Q,rfl,lt,nn,inv,grid,last,fit⟩ := early k e j m hc ho hj
    have short := short_menu k (e+1) (4*b.val+c) m hc ho
    exact early_grid_net ⟨b,c,V,Q,rfl,lt,nn,paid_rows hj short inv,grid,last,fit⟩
  intro k e p m hc ho lo hi
  obtain ⟨D,pos,fit⟩ := late k e p m hc ho lo hi
  exact grid_by_value hi pos fit
#print axioms net_from_cells
end
end Uniform2754.PriceBridge.OrderedReserve
