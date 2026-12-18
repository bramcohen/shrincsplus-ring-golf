import GuardMoments
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
open ShrincsGolfCandidate.CodeW Finset _root_.Short2755.Primary.Grid.Join.Measure
noncomputable section
set_option maxHeartbeats 2500000

theorem ownerMoment (i : Fin 31) (b : Fin (load i) → Front) (j : Fin 512) (k : ℕ) :
    umean (split i).A (fun x => (fundsAt (split i) b j x)^k) =
      (preMass i b j)^k * ((∑ g : Fin k → Guard, compressed (count i b j) g) /
         (1020:ℚ)^k / (1020:ℚ)^(count i b j)) := by
  rw [singleOwner i b j (fun r => r^k), ← momentLaw]
  unfold law
  simp only [mul_pow,umean_mul_left]
#print axioms ownerMoment
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal
