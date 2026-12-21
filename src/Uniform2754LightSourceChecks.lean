import Uniform2754T2Sources
import Uniform2754LightSlotSource

/-! UNTESTED. Local integer checks for the source predicates. Each
matrix row and each arrival window can be verified independently. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Paired Reuse Paths
open _root_.Uniform2754.LightSlotGrid
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 32000

def matrixRowCheck (u b q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (k : ℕ) (h : Bool) (g d : ℕ) : Bool :=
  (List.range (min 8 (q-k) + 1)).all fun n =>
    (List.range (n+1)).all fun e =>
      decide (slotLiteral u b q k n e h next g d ≤
        digit (((2*k+h.toNat)*6+g)*4+d) (n*(n+1)/2+e))

theorem matrix_of_rows (u b q : ℕ) (next : Menu) (digit : ℕ → ℕ → ℕ)
    (rows : ∀ k ≤ q, ∀ h : Bool, ∀ g < 6, ∀ d < 4,
      matrixRowCheck u b q next digit k h g d = true) :
    MatrixSource u b q next digit := by
  intro k h g hg d hd n hn ok e he
  have row := rows k (by omega) h g hg d hd
  simp only [matrixRowCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at row
  exact row n (by omega) e (by omega)

#print axioms matrix_of_rows

def profileCheck (u b q : ℕ) (coeff : Window → ℕ → ℕ → ℕ) (w : Window) : Bool :=
  let grid := arrivalGrid u b q w
  (List.range (min 8 (q-w.k-w.x) + 1)).all fun n =>
    (List.range (n+1)).all fun e =>
      decide (2^32 * gridDigit grid n e ≤ coeff w n e * (den u b / 4096)^n)

theorem profile_of_windows (u b q : ℕ) (coeff : Window → ℕ → ℕ → ℕ)
    (checks : ∀ w, domain q w → profileCheck u b q coeff w = true) :
    ProfileSource u b q coeff := by
  intro w hw n hn ok e he
  have test := checks w hw
  simp only [profileCheck, List.all_eq_true, List.mem_range, decide_eq_true_eq] at test
  obtain ⟨size, _, _, _, _, hy, hz⟩ := hw
  have hc := groups_le w u b q size hy hz
  rw [arrival_eq, ← arrivalGrid_eq u b q w hc n e hn (by omega) he]
  exact test n (by omega) e (by omega)

#print axioms profile_of_windows

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
