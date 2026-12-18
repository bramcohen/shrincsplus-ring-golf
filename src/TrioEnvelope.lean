import TrioSeam
namespace Short2755.Primary.Trio
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def exceptional (p : Phys) := seam p=0 ∨ seam p=2047 ∨ seam p=2048
def flag (j : ℕ) (p : Phys) := if seam p=j then (1:ℚ) else 0
def envelope (a b : ℚ) (p : Phys) := if exceptional p then b else a
theorem envelopeMean {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    umean Phys (envelope a b) ≤ a + 3/2048*b := by
  have d (p : Phys) : envelope a b p ≤ a+(flag 0 p+flag 2047 p+flag 2048 p)*b := by
    unfold envelope exceptional flag
    split_ifs <;> first | omega | linarith
  have h := umean_mono d
  rw [umean_add,umean_const,umean_mul_right,umean_add,umean_add] at h
  apply h.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_right _ hb
  unfold flag
  linarith only [atom 0,atom 2047,atom 2048]

def scaledOut (n : ℕ) := (n:ℚ)/2^146
def transfer (i : Fin 31) (a b : ℕ) := ∀ p, target i p ≤ envelope (scaledOut a) (scaledOut b) p
theorem applyTransfer {i : Fin 31} {a b : ℕ} (h : transfer i a b) :
    averageCost i ≤ Cells.weight Windows.G i * ActiveCert.size i *
      (scaledOut a + 3/2048*scaledOut b) := by
  apply (targetFirst i).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Cells.nonneg _ _) (ActiveCert.positive _))
  exact (umean_mono h).trans (envelopeMean (by unfold scaledOut; positivity) (by unfold scaledOut; positivity))
#print axioms applyTransfer
end
end Short2755.Primary.Trio
