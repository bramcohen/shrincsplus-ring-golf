import Uniform2754LightMatrixBridge

/-! UNTESTED. A single bank for blocks two through seven covers all widths. Only block one distinguishes widths. Certificates at the largest load also cover smaller loads. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paths Paired Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightCost
noncomputable section
set_option maxHeartbeats 2800000
namespace FitMenu

open Paired.RapidRank
open _root_.Uniform2754.LightMatrixBank

def invoiceBank (first : Fin 3 → Bank) (rest : Bank) (i : Fin 3) (b : ℕ) :=
  if b = 1 then first i else rest

theorem MatrixValid.invoice (width : Fin 3 → ℕ) {q : ℕ} {first : Fin 3 → Bank} {rest : Bank}
    (one : ∀ i, MatrixValid (width i) 1 q (first i))
    (shared : MatrixValid 16 2 q rest) (i : Fin 3) (b k : ℕ)
    (lo : 1 ≤ b) (hi : b ≤ 7) (size : k ≤ q) :
    MatrixValid (width i) b k (invoiceBank first rest i b) := by
  intro n hn e he
  by_cases head : b = 1
  · subst b
    exact one i n (hn.trans size) e he
  · have same : kindAt (width i) b = kindAt 16 2 := by
      simp [kindAt, show b ≠ 0 by omega, head, show b < 8 by omega]
    rw [invoiceBank, if_neg head, same]
    exact shared n (hn.trans size) e he

#print axioms MatrixValid.invoice
end FitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
