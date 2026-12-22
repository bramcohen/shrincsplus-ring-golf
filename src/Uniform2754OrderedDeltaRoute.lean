import Uniform2754OrderedAssignmentGrid
import Uniform2754OrderedDeltaCell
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


def assignmentDelta (δ : Delta) (k : Fin 3) (e : ℕ) (p : Fin 44) (m : Fin 9) : Prop :=
  ∃ (b : Fin 11) (c : ℕ) (V : (Fin (e+1) → Paired.Status) → ℚ) (Q : ℕ → Paired.Scalar),
    4*b.val+c=p.val ∧ c<4 ∧ (∀ g, 0 ≤ V g) ∧
    Conditional.assignmentBudget (e+1) p (b.val+1) m V ∧
    Mixed.Fine.GridRows (Event.width k) (e+1) b Q ∧
    (∀ i l g w, Mixed.Tracks b.val g w → Mixed.FullTag b.val g w →
      Native.last b c (Event.width k) V i l g ≤ Q b.val i l w) ∧
    Link.cellWeight k e p.val * Load.unitCap k * Paired.starting (Event.width k) (e+1) false (Q 0) ≤
      (EndTable.endTicks k.val (e+1) p.val m.val : ℚ) / 2^20 +
        Link.cellWeight k e p.val * δ k (e+1) p.val m

theorem delta_of_assignments (S : Schedule) (δ : Delta)
    (nn : ∀ k n j m, 0 ≤ δ k n j m) (limited : deltaTotal δ ≤ 993375 / 2^20)
    (early : ∀ k e (p : Fin 44) m, Link.Cell k e p.val m → ¬ proj k (e+1) p.val m →
      p.val < 32 → assignmentDelta δ k e p m)
    (late : ∀ k e (p : Fin 44) m, Link.Cell k e p.val m → ¬ proj k (e+1) p.val m →
      32 ≤ p.val → p.val < 36 → GridFit k e p m) : DeltaPriced := by
  refine ⟨S,δ,nn,limited,?_⟩
  intro k e j m hc ho
  by_cases hj : j < 32
  · obtain ⟨b,c,V,Q,eq,lt,pos,r,grid,last,fit⟩ := early k e ⟨j,by omega⟩ m hc ho hj
    change 4*b.val+c=j at eq
    subst j
    have short := short_menu k (e+1) (4*b.val+c) m hc ho
    have lo : 26 ≤ 4*b.val+c := by
      rcases hc.1 with ⟨_,h,_⟩ | ⟨_,h,_⟩ <;> omega
    have pay : Native.Paid k (e+1) b c (uncharged S (4*b.val+c) m) V :=
      Conditional.retainedPaid lo hj lt short
        (r.retained lo (by omega) (show 4*b.val+c+1 ≤ 4*(b.val+1) by omega)
          (show 4*(b.val+1) ≤ 4*b.val+c+1+3 by omega) short)
    have cost := Mixed.Fine.fullNativeCost (Nat.succ_pos _) lt
      (fun _ _ ev => ev.1.1.1) V pos pay Q grid last
    rw [targetCost] at cost
    have bound := (splitPiece k (e+1) (4*b.val+c) m (cuts (4*b.val+c))
      (discard S k (e+1) (4*b.val+c) m)).le.trans (add_le_add cost le_rfl)
    have hw : 0 ≤ Link.cellWeight k e (4*b.val+c) := by
      unfold Link.cellWeight
      split <;> exact weightBy_nonneg _ _ _
    rw [netDelta,if_pos hj]
    rw [mul_assoc] at fit
    exact (mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr bound) hw).trans fit
  have hi : j < 36 := by
    rcases hc.1 with ⟨_,_,a⟩|⟨_,_,a⟩ <;> omega
  let p : Fin 44 := ⟨j,by omega⟩
  rw [netDelta,if_neg hj,mul_zero,add_zero]
  exact grid_net (p:=p) S hc ho (le_of_not_gt hj) hi (late k e p m hc ho (le_of_not_gt hj) hi)

#print axioms delta_of_assignments
end
end Uniform2754.PriceBridge.OrderedReserve
