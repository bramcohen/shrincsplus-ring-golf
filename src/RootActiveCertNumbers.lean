import RootActiveCertFull
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootPrice
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000

def cell (i : Fin 31) (g : ℚ → ℚ) :=
  Cells.weight Windows.G i * umean (Hist i) (fun H => g (obs i H))
def upper (i : Fin 31) := Cells.weight Windows.G i * (size i * ceiling (load i))
def three (g : ℚ → ℚ) := cell 6 g + cell 7 g + cell 8 g

theorem individual (i : Fin 31) : cell i price ≤ cell i id ∧ cell i id ≤ upper i :=
  ⟨mul_le_mul_of_nonneg_left (clipped i) (Cells.nonneg _ _),
   mul_le_mul_of_nonneg_left (bound i) (Cells.nonneg _ _)⟩

theorem values : upper 6 ≤ 262894*10^22 ∧ upper 7 ≤ 163537*10^22 ∧
    upper 8 ≤ 95702*10^22 := by decide +kernel

theorem allThree : three price ≤ three id ∧ three id ≤ 522133*10^22 := by
  exact ⟨add_le_add (add_le_add (individual 6).1 (individual 7).1) (individual 8).1,
    (add_le_add (add_le_add ((individual 6).2.trans values.1) ((individual 7).2.trans values.2.1))
      ((individual 8).2.trans values.2.2)).trans (by decide +kernel)⟩
#print axioms allThree
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
