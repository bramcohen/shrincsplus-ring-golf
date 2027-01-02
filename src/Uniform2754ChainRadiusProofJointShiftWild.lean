import Uniform2754ChainRadiusProofJointShiftForwardPrice
import Uniform2754ChainWarmProofTraceRootFast
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ

def wildDue (q : ℕ) (A : PairCharges) (G : MaxEvt) : ℕ → ℕ → ℚ
  | 0, l => G 7 l
  | p+1, l => fallback q 26 l (majorant A p l) (wildDue q A G p) + G (index p) l

variable {q u : ℕ} {A : PairCharges} {D : EndCharges} {E : Evt} {G : MaxEvt}

theorem wildPos (gp : ∀ b l,0 ≤ G b l) (p l : ℕ) : 0 ≤ wildDue q A G p l := by
  induction p generalizing l with
  | zero => exact gp _ _
  | succ p ih =>
    rw [wildDue]
    apply add_nonneg _ (gp _ _)
    unfold fallback banded lift scan
    iterate 2
      apply sum_nonneg
      intro i _
      apply mul_nonneg (by unfold Cohorts.unit; positivity)
    dsimp only
    split
    · exact sum_nonneg fun j _ => mul_nonneg (peakNN ..) (ih j)
    exact le_rfl

theorem wildBound (hu : Width u) (h : Accounts u q A D) (gp : ∀ b l,0 ≤ G b l)
    (upper : ∀ b s,Sound s q → E b s ≤ G b s.base.lit)
    (p : ℕ) (s : Marked) (hs : Sound s q) :
    singleCost u q A E p s ≤ wildDue q A G p s.base.lit := by
  induction p generalizing s with
  | zero => exact upper _ _ hs
  | succ p ih =>
    rw [singleCost,wildDue]
    refine add_le_add ?_ (upper _ _ hs)
    exact fallbackBound (w:=index p) hu hs h (by unfold index; simp; omega)
      (wildPos gp p) ih (fun _ _ => peakNN ..)
      (fun n t ht _ _ j _ => peakUpper (fun a => A (index p) ∅ s.base.lit n a j false +
        A (index p) ∅ s.base.lit n a j true) ht)

theorem finePos (h : Accounts u q A D) (ep : ∀ b s,0 ≤ E b s)
    (p : ℕ) (s : Marked) (hs : Sound s q) :
    0 ≤ singleCost u q A E p s := by
  induction p generalizing s with
  | zero => exact ep _ _
  | succ p ih =>
    rw [singleCost]
    apply add_nonneg _ (ep _ _)
    have hb : (index p).val < 8 := by unfold index; simp; omega
    have e : (0 : ℚ) = ∑ i ∈ (∅ : Finset ℕ),taggedEstimate u 26 q (index p) ∅ s
        (fun _ _ _ _ _ => (0:ℚ)) := by rw [sum_empty]
    refine e.le.trans (ChainRim.pairMany (∅ : Finset ℕ) (fun _ _ _ _ _ _ => 0) _ _
      hs ?_ (h.stop _ _ _) ?_)
    · exact fun n t c r _ j hj z => h.safe (index p) hb ∅ _ _ _ r.1 r.fit.2.1 j hj z
    intro n t c r _ j hj z hz
    refine ⟨by simp,fun guard => ?_⟩
    rw [sum_empty]
    exact ih _ (hs.advance r hj hz guard)
#print axioms wildBound
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
