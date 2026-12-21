import Uniform2754CarrierGridCheck
import Uniform2754CarrierGridLink
import Uniform2754CarrierGridProbe

/-! One Boolean certificate for the grid identities and all the
integer rank inequalities at a pair of exponents. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.CarrierGrid _root_.Alias29.Radix
noncomputable section
namespace Coins.Visits

def indexed (b : ℕ) (u : ℕ → ℕ) : Cells :=
  packedCells b (fun M => u (number.symm M).val)

theorem paid_grid {j : Fin 11} {xs : Runs ℕ} {b k d a c mx my : ℕ}
    {p : ℕ → Runs Point} {u y : ℕ → ℕ}
    (rows : samplesAt j.val = spread xs)
    (cols : ∀ s : Fin 16, _root_.Uniform2754.CarrierGrid.project j.val (flag (decode s)) xs = p s.val)
    (ha : 0 < a) (hc : 0 < c) (lx : a*mx ≤ 2^b-1) (ly : c*my ≤ 2^(b+1)-1)
    (room : 16*mx < 2^(b+1))
    (ok : _root_.Uniform2754.CarrierGrid.check b k d a c mx my p u y = true) :
    VerifyGrid (some j) k d (2^(b+1)) (indexed (b+1) u) ∧
    ∀ i ≤ k+d, ∀ M, a * indexed (b+1) u i M ≤ c * indexed (b+1) y i M := by
  obtain ⟨h,fit⟩ := _root_.Uniform2754.CarrierGrid.checked ha hc lx ly ok
  refine ⟨packed_verify room fit ?_ ?_, fun i hi M => h.bounded (number.symm M) i hi⟩
  · intro S
    obtain ⟨s,rfl⟩ := number.surjective S
    change probe (some j) k d (decode s) 1 < _
    rw [probe_runs rows,cols]
    exact h.mass s
  · intro S
    obtain ⟨s,rfl⟩ := number.surjective S
    change probe (some j) k d (decode s) _ = _
    rw [probe_runs rows,cols]
    exact h.exactSum s

#print axioms paid_grid
end Coins.Visits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
