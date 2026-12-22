import Uniform2754OrderedDeltaSum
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


namespace EarlyAllowance

def Booked (k : Fin 3) (e : ℕ) (p : Fin 44) (m : Fin 9) : Prop :=
  ∃ (b : Fin 11) (c : ℕ) (V : (Fin (e+1) → Paired.Status) → ℚ) (Q : ℕ → Paired.Scalar),
    4*b.val+c=p.val ∧ c<4 ∧ (∀ g, 0 ≤ V g) ∧
    Conditional.assignmentBudget (e+1) p (b.val+1) m V ∧
    Mixed.Fine.GridRows (Event.width k) (e+1) b Q ∧
    (∀ i l g w, Mixed.Tracks b.val g w → Mixed.FullTag b.val g w →
      Native.last b c (Event.width k) V i l g ≤ Q b.val i l w) ∧
    Link.cellWeight k e p.val * Load.unitCap k * Paired.starting (Event.width k) (e+1) false (Q 0) ≤
      ((EndTable.endTicks k.val (e+1) p.val m.val + ticks k (e+1) p.val m : ℕ) : ℚ) / 2^20

theorem priced (S : Schedule)
    (early : ∀ k e (p : Fin 44) m, Link.Cell k e p.val m → ¬ proj k (e+1) p.val m →
      p.val < 32 → Booked k e p m)
    (late : ∀ k e (p : Fin 44) m, Link.Cell k e p.val m → ¬ proj k (e+1) p.val m →
      32 ≤ p.val → p.val < 36 → GridFit k e p m) : DeltaPriced := by
  refine delta_of_assignments S charge charge_nn total_le ?_ late
  intro k e p m hc ho hj
  obtain ⟨b,c,V,Q,eq,lt,pos,r,grid,last,fit⟩ := early k e p m hc ho hj
  refine ⟨b,c,V,Q,eq,lt,pos,r,grid,last,?_⟩
  have he : AtBy fineDest k e := by
    rcases hc.1 with ⟨h,_,_⟩ | ⟨_,_,_⟩
    · exact h
    omega
  have hw : Link.cellWeight k e p.val = weightBy fineDest k e := if_pos hj
  rw [Nat.cast_add,add_div] at fit
  rwa [hw,charge_eq he,← hw]

#print axioms priced
end EarlyAllowance
end
end Uniform2754.PriceBridge.OrderedReserve
