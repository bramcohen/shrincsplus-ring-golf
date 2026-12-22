import Uniform2754LightFullMatrix

/-! UNTESTED. Per-stage checks for the joined load bills. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired Reuse Reuse.Later
open PhysicalSum.ChainRim.Duty.LatePair.Joint
noncomputable section
set_option maxHeartbeats 2400000

open _root_.Uniform2754.LightSlotTail

/-- Both budget tests use the same contraction. The packed tail
is consulted only on windows with more than eight possible arrivals. -/
def factoredWindow (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (cut : Window → ℕ) (w : Window) : Bool :=
  let amount := fun c h => (den u b / 4096)^q *
    matrixTotal q c next digit w h (coeff (profileRep w))
  if q-w.k-w.x ≤ 8 then
    decide (∀ h : Bool, 999 * amount (q-w.k-w.x) h ≤
      2^32 * S^(w.x+w.y) * (1000 * budget u b q p h w))
  else
    let c := min (cut w) (min 8 q)
    decide (∀ h : Bool, 1999 * amount c h ≤
      2^32 * S^(w.x+w.y) * (2000 * budget u b q p h w) ∧
      2000 * packedSpill q c (Paired.Duty.RefinedGate.ArrivalExpansion.groups w u b q)
        (groupedCap (fun _ => range 6 ×ˢ range 4) (tailMenu u b q next w)
          (tailPeak u b q next h w)) ≤ S^(w.x+w.y) * budget u b q p h w)

theorem factoredWindow_eq (u b q : ℕ) (p next : Menu) (digit : ℕ → ℕ → ℕ)
    (coeff : Window → ℕ → ℕ → ℕ) (cut : Window → ℕ) :
    factoredWindow u b q p next digit coeff cut = adaptiveWindow u b q p next digit coeff cut := by
  funext w
  simp only [factoredWindow, adaptiveWindow, fullMatrixCheck, stageWindowCheck, matrixTotal_eq]

#print axioms factoredWindow_eq

theorem stage_factored (i : Fin 3) (m q : ℕ) (p next : Menu)
    (digit : ℕ → ℕ → ℕ) (coeff : Window → ℕ → ℕ → ℕ) (cut : Window → ℕ)
    (matrix : ∀ k ≤ q, matrixSlice (Event.width i) (7-(m+1)) q next digit k = true)
    (profiles : ∀ k ≤ q, profileBatch (Event.width i) (7-(m+1)) q
      (fun w => coeff (profileRep w)) k = true)
    (windows : ∀ k ≤ q, windowSlice q k
      (factoredWindow (Event.width i) (7-(m+1)) q p next digit coeff cut) = true) :
    Stage (Event.width i) (7-(m+1)) q p next := by
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  rw [factoredWindow_eq] at windows
  exact stage_adaptive _ _ q p next digit coeff cut
    (Paired.validUnit hu (show 7-(m+1) < 11 by omega)).2 matrix profiles windows

#print axioms stage_factored

open Bands.Cohorts.ChainRim.Adjusted.Tight.Forward.RoundedRates.Fallback (peakN peakEq)

/-- The peak before truncation depends on k but not on any other
window field. A window need only check its remaining capacity. -/
def spillPeak (u b q : ℕ) (next : Menu) (h : Bool) (k n g d : ℕ) :=
  peakN (fun e => slotLiteral u b q k n e h next g d) (n+1)

theorem spillPeak_eq (u b q : ℕ) (next : Menu) (h : Bool) (w : Window)
    (n : ℕ) (i : ℕ × ℕ) :
    (if w.k+w.x+n ≤ q then spillPeak u b q next h w.k n i.1 i.2 else 0) =
      tailPeak u b q next h w n i := by
  by_cases ok : w.k+w.x+n ≤ q
  · simp only [if_pos ok, spillPeak, peakEq, tailPeak, tailPart]
  · rw [if_neg ok, tailPeak]
    symm
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le fun e _ => by rw [tailPart, if_neg ok]

def spillRow (u b q : ℕ) (next : Menu) (h : Bool) (w : Window) (n : ℕ) :=
  if w.k+w.x+n ≤ q then
    _root_.Uniform2754.LightCost.sumTo (fun g =>
      _root_.Uniform2754.LightCost.sumTo (fun d =>
        tailMenu u b q next w n (g,d) * spillPeak u b q next h w.k n g d) 4) 6
  else 0

theorem spillRow_eq (u b q : ℕ) (next : Menu) (h : Bool) (w : Window) :
    spillRow u b q next h w =
      groupedCap (fun _ => range 6 ×ˢ range 4) (tailMenu u b q next w)
        (tailPeak u b q next h w) := by
  funext n
  rw [spillRow, groupedCap, Finset.sum_product]
  by_cases ok : w.k+w.x+n ≤ q
  · simp only [if_pos ok, lightSumTo_eq, ← spillPeak_eq]
  · simp only [if_neg ok, ← spillPeak_eq, mul_zero, sum_const_zero]

#print axioms spillRow_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
