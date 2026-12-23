import Uniform2754LightFoldCell
import Uniform2754LightMatrixKernels

/-! UNTESTED. Exact continuation tile checks through the folded cell. `foldCheck` is `shortCheck` with
`foldCell` in place of `shortCell`; `foldCheck_eq` identifies them (through `foldCell_eq` and `flatCell_eq`),
and `ContinuationTiles_of_fold` turns fold checks at every age triple into `FitMenu.ContinuationTiles`.
No `sorry`. -/
namespace Uniform2754.LightKernelWords
open Uniform2754.LightRows Uniform2754.LightCost

def foldCheck (M : Words) (p : Nat → Nat → Nat) (k n e : Nat) (v : Nat → Nat → Nat) :=
  (List.range 6).all fun g => (List.range 4).all fun d =>
    v g d == foldCell M p k n e g d

theorem foldCheck_eq (M : Words) (p : Nat → Nat → Nat) (k n e : Nat) (v : Nat → Nat → Nat) :
    foldCheck M p k n e v = shortCheck M p k n e v := by
  simp only [foldCheck, shortCheck, foldCell_eq, flatCell_eq]

#print axioms foldCheck_eq
end Uniform2754.LightKernelWords

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
namespace FitMenu

open _root_.Uniform2754.LightMatrixBank
open _root_.Uniform2754.LightKernelWords

theorem ContinuationTiles_of_fold {M : Bank} {q : ℕ} {p : Menu} {K : Bool → LaneTable}
    (ok : ∀ i, ∀ k ≤ q, ∀ n ≤ q-k, ∀ e ≤ n,
      foldCheck (_root_.Uniform2754.LightMatrixBank.continuation M i) p k n e (K i k n e) = true) :
    ContinuationTiles M q p K := by
  intro i k hk n hn e he
  rw [← foldCheck_eq]
  exact ok i k hk n hn e he

#print axioms ContinuationTiles_of_fold
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
