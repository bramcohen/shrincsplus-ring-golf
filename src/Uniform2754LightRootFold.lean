import Uniform2754LightSparseFold
import Uniform2754LightRootParts

/-! UNTESTED. The root numerator through the folded sparse pass: `rootFolded u q p` is `rootSparseQ` with each
`sparsePass` replaced by `foldedSparse`, `rootTerm_fold` is the per-count term, and the equalities let the
split bounds `rootTermsOk` be checked on the fold. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad

def rootTermFold (u q : ℕ) (p : Menu) (l : ℕ) : ℕ :=
  q.choose l * ((u-1)^(q-l) *
    FitMenu.foldedSparse u 0 q p false false (Paired.Duty.start (Reuse.origin l)))

theorem rootTermFold_eq (u q : ℕ) (p : Menu) (l : ℕ) : rootTermFold u q p l = rootTerm u q p l := by
  unfold rootTermFold rootTerm
  rw [FitMenu.foldedSparse_eq]

def rootTermsFoldOk (u q : ℕ) (p : Menu) (c : ℕ → ℕ) : Bool :=
  (List.range (q+1)).all fun l => decide (rootTermFold u q p l ≤ c l)

theorem rootTermsOk_of_fold (u q : ℕ) (p : Menu) (c : ℕ → ℕ)
    (ok : rootTermsFoldOk u q p c = true) : rootTermsOk u q p c = true := by
  unfold rootTermsFoldOk at ok
  unfold rootTermsOk
  rw [List.all_eq_true] at ok ⊢
  intro l hl
  have := of_decide_eq_true (ok l hl)
  rw [rootTermFold_eq] at this
  exact decide_eq_true this

#print axioms rootTermFold_eq
#print axioms rootTermsOk_of_fold
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
