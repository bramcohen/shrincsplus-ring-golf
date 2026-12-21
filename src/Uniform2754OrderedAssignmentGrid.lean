import Uniform2754OrderedAssignmentBudget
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


def assignmentRoute (k : Fin 3) (e : ℕ) (p : Fin 44) (m : Fin 9) : Prop :=
  ∃ (b : Fin 11) (c : ℕ) (V : (Fin (e+1) → Paired.Status) → ℚ) (Q : ℕ → Paired.Scalar),
    4*b.val+c=p.val ∧ c<4 ∧ (∀ g, 0 ≤ V g) ∧
    Conditional.assignmentBudget (e+1) p (b.val+1) m V ∧
    Mixed.Fine.GridRows (Event.width k) (e+1) b Q ∧
    (∀ i l g w, Mixed.Tracks b.val g w → Mixed.FullTag b.val g w →
      Native.last b c (Event.width k) V i l g ≤ Q b.val i l w) ∧
    Link.cellWeight k e p.val * Load.unitCap k * Paired.starting (Event.width k) (e+1) false (Q 0) ≤
      (EndTable.endTicks k.val (e+1) p.val m.val : ℚ) / 2^20

theorem net_of_assignments (S : Schedule)
    (early : ∀ k e (p : Fin 44) m, Link.Cell k e p.val m → ¬ proj k (e+1) p.val m →
      p.val < 32 → assignmentRoute k e p m)
    (late : ∀ k e (p : Fin 44) m, Link.Cell k e p.val m → ¬ proj k (e+1) p.val m →
      32 ≤ p.val → p.val < 36 → GridFit k e p m) : NetPriced := by
  refine net_of_retained S ?_ late
  intro k e j m hc ho hj
  obtain ⟨b,c,V,Q,eq,lt,nn,r,grid,last,fit⟩ :=
    early k e j m hc ho hj
  have short := short_menu k (e+1) j.val m hc ho
  have lo : 26 ≤ j.val := by
    rcases hc.1 with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> omega
  exact ⟨b,c,V,Q,eq,lt,nn,r.retained lo (by omega) (by omega) (by omega) short,grid,last,fit⟩
#print axioms net_of_assignments
end
end Uniform2754.PriceBridge.OrderedReserve
