import Uniform2754LightWeightUpper
import Uniform2754LightInvoiceAmounts
import Uniform2754LightPaidPrefix
import Uniform2754LightWindowTile

/-! UNTESTED. Only charged binary-label starts need checks. Within a
charged start skip every lane with a zero incoming coefficient. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def upperDemand (A : TicketInputs) (t : Fin 28) (b : ℕ) (i : Fin 3)
    (T W : FitMenu.WeightTable) (w : Window) : Bool :=
  if w.tx < 2 ∧ w.ty < 2 ∧ w.tz < 2 ∧ A.ordinary i (b-1) w + A.wild i (b-1) w.k ≠ 0 then
    (List.range (t.val+1-w.k-w.x+1)).all fun n =>
      (List.range (n+1)).all fun e =>
        if T (FitMenu.firstZero w) n e = 0 then true else
        decide (FitMenu.laneWeight (Event.width i) b (t.val+1) (A.menus i (6-b))
          false false w n e ≤ W (FitMenu.weightKey (t.val+1) n w) n e)
  else true

theorem amount_of_upperDemand {A : TicketInputs} {t : Fin 28} {b : ℕ} {i : Fin 3}
    {T W : FitMenu.WeightTable}
    (ok : ∀ k ≤ t.val+1, ∀ x ≤ t.val+1-k,
      windowTile (t.val+1) k x (upperDemand A t b i T W) = true) :
    AmountBound A t b i T W := by
  unfold AmountBound FitMenu.tableAmount FitMenu.pairedAmount
  apply prefix_le_on_paid
  intro w marked used
  obtain ⟨hw, hx, hy, hz⟩ := marked
  apply FitMenu.tablePass_le_paired w hw
  intro n hn e he nz
  have test := windowTiles_sound ok w hw
  have active : w.tx < 2 ∧ w.ty < 2 ∧ w.tz < 2 ∧
      A.ordinary i (b-1) w + A.wild i (b-1) w.k ≠ 0 := ⟨hx, hy, hz, used⟩
  simp only [upperDemand, if_pos active, List.all_eq_true,
    List.mem_range] at test
  have entry := test n (Nat.lt_succ_of_le hn) e (Nat.lt_succ_of_le he)
  rw [if_neg nz] at entry
  exact of_decide_eq_true entry

#print axioms amount_of_upperDemand
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
