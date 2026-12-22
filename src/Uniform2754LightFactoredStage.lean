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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
