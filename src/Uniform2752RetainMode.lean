import Uniform2752RetainInvoice
import Uniform2754ChainRadiusProofJointShiftLightWalk
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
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
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)
open Paired.Duty.Numeric
open _root_.AgeWords
open Paired.RapidRank
namespace Later
open _root_.Uniform2752.RetainMajorant
set_option autoImplicit false

def bitCost (C u b q : ℕ) (st : BitState) (i j : Bool)
    (F : Bool → Bool → BitState → ℕ) (n : ℕ) :=
  let w := installedWindow st.toWindow
  if st.k+st.x+n ≤ q then
    (den u b)^(q-n) * (16*radix b)^(q-(st.k+n)) *
      ∑ s ∈ range (st.k+n+1), ∑ h : Bool, ∑ t : Fin 4,
        slicedBill C u b q w i j (incomingWord u b q w) n s h t *
          F h true (st.step q (st.k+n) s (if s=st.k+n then 0 else t.val))
  else 0

def modeRoll (C u q : ℕ) (G : Paired.Duty.Numeric.Kernel) :
    ℕ → Bool → Bool → BitState → ℕ
  | 0, i, j, st => G i j (installedWindow st.toWindow)
  | m+1, i, j, st => ∑ n ∈ range (q+1),
      bitCost C u (7-(m+1)) q st i j (modeRoll C u q G m) n

theorem mode_upper (C u q : ℕ) (G : Paired.Duty.Numeric.Kernel)
    (endLe : ∀ i j w, ValidTags w →
      G i j (installedWindow w) ≤ G i j (installedWindow (bitLift w)))
    (m : ℕ) (i j : Bool) (w : Uniform2752.RetainMajorant.Window) (hw : ValidTags w) :
    slicedRoll C u q G m i j (installedWindow w) ≤
      modeRoll C u q G m i j (BitState.ofWindow w) := by
  induction m generalizing i j w with
  | zero =>
    rw [slicedRoll, modeRoll, ofWindow_toWindow]
    exact endLe i j w hw
  | succ m ih =>
    have incoming (b r : ℕ) :
        incomingWord u b q (installedWindow w) r ≤
          incomingWord u b q (installedWindow (bitLift w)) r := by
      unfold incomingWord
      rw [← JoinedAge.Gate.word_eq (installedWindow w) u b q r,
          ← JoinedAge.Gate.word_eq (installedWindow (bitLift w)) u b q r]
      exact joinedWord_le_bitLift hw (den u b) (num u b) q r
    simp only [slicedRoll, slicedPass, modeRoll]
    refine sum_le_sum fun n _ => ?_
    simp only [slicedCost, bitCost, ofWindow_toWindow,
      show (installedWindow w).k = w.k from rfl,
      show (installedWindow w).x = w.x from rfl,
      show (BitState.ofWindow w).k = w.k from rfl,
      show (BitState.ofWindow w).x = w.x from rfl]
    by_cases active : w.k + w.x + n ≤ q
    · simp only [if_pos active]
      refine Nat.mul_le_mul_left _ (sum_le_sum fun s hs =>
        sum_le_sum fun h _ => sum_le_sum fun t _ => Nat.mul_le_mul ?_ ?_)
      · unfold slicedBill
        exact sum_le_sum fun e _ => Nat.mul_le_mul_right _ (incoming _ (lane q n e))
      · have child := ih h true _
          (validTags_fullStep hw q (w.k+n) s t.val (Nat.le_of_lt_succ (mem_range.mp hs)) t.isLt)
        rw [ofWindow_fullStep] at child
        exact child
    · simp only [if_neg active, le_refl]

theorem mode_invoice (C R u q : ℕ) (a : Fin 3) (d : Fin 4) (fst : Bool)
    (m : ℕ) (i j : Bool) (w : Uniform2752.RetainMajorant.Window) (hw : ValidTags w) :
    slicedRoll C u q (fun h _ v => WideFinal.invoice C R a q d h fst v) m i j
      (installedWindow w) ≤
    modeRoll C u q (fun h _ v => WideFinal.invoice C R a q d h fst v) m i j
      (BitState.ofWindow w) := by
  refine mode_upper C u q _ ?_ m i j w hw
  intro h _ v hv
  cases h
  · exact fee_bit C R a q d fst 0 (by decide) v hv
  · exact fee_bit C R a q d fst 1 (by decide) v hv

theorem walk_mode_invoice (C R u q : ℕ) (a : Fin 3) (d : Fin 4) (fst : Bool)
    (hc : C ≤ 8) (hu : u ≤ 64) (hq : q ≤ 28)
    (m : ℕ) (i j : Bool) (w : Uniform2752.RetainMajorant.Window) (hw : ValidTags w)
    (hv : valid (installedWindow w) q) :
    walk C u q (fun h _ v => WideFinal.invoice C R a q d h fst v) m i j
      (installedWindow w) ≤
    modeRoll C u q (fun h _ v => WideFinal.invoice C R a q d h fst v) m i j
      (BitState.ofWindow w) := by
  rw [walkEq C u q _ hc hu hq m i j _ hv]
  exact mode_invoice C R u q a d fst m i j w hw

#print axioms mode_upper
#print axioms mode_invoice
#print axioms walk_mode_invoice

end Later
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
