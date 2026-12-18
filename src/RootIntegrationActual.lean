import RootIntegrationRetry
namespace Short2755.Primary.Grid.Join.CoverageSplit.RootInput
open ShrincsGolfCandidate.CodeW Finset Placement.Decode Shared Windows Credit Coverage Ledger
open _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def source (i : Fin 31) (H : Fin (load i) → Draw) :=
  umean Draw (fun x => RootPrice.score (layer i)
    (fun n => unpack (16*2^layer i) (H n)) (unpack (16*2^layer i) x))

theorem historyObs (i : Fin 31) (g : ℚ → ℚ) :
    umean (Fin (load i) → Draw) (fun H => g (source i H)) =
    umean (Hist i) (fun H => g (obs i H)) := by
  unfold source
  simp_rw [sample]
  exact helpers (16*2^layer i) (load i) (fun H => g (obs i H))

def ledger (w : Row) (g : ℚ → ℚ) :=
  ∑ i, Cells.weight w i * umean (Fin (load i) → Draw) (fun H => g (source i H))

theorem transfer (w : Row) (g : ℚ → ℚ) : ledger w g = Ledger.total w g := by
  unfold ledger Ledger.total
  simp_rw [historyObs]

theorem selected (w : Row) (g : ℚ → ℚ) (hg : ∀ x, 0 ≤ x → 0 ≤ g x)
    (mask : ∀ i, (Fin (load i) → Draw) → Bool) :
    (∑ i, Cells.weight w i * umean (Fin (load i) → Draw)
      (fun H => if mask i H then g (source i H) else 0)) ≤ Ledger.total w g := by
  rw [←transfer]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (Cells.nonneg w i)
  apply umean_mono
  intro H
  split
  · exact le_rfl
  · exact hg _ (umean_nonneg (fun x => RootPrice.nn _ _ _))

#print axioms transfer
#print axioms selected
end
end Short2755.Primary.Grid.Join.CoverageSplit.RootInput
