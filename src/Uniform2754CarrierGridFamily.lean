import Uniform2754CarrierGridWeight
import Uniform2754CarrierGridLoad

/-! Obtain the rank inequality for any split of a certified load. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.CarrierGrid
noncomputable section
namespace Coins.Visits

theorem flag_decode (s : Fin 16) : flag (decode s) = fun i => s.val.testBit i.val := by
  funext i
  simp [flag,mem_decode]

theorem load_weight {j : Fin 11} {xs : Runs ℕ} {k d : ℕ} {w : ℕ → ℕ → ℕ}
    (rows : samplesAt j.val = spread xs)
    (ok : _root_.Uniform2754.CarrierGrid.Load j.val (k+d) xs w) :
    ∃ W, Checked (some j) k d W ∧ ∀ i ≤ k+d, ∀ M,
      0 ≤ W i M ∧ W i M * 2^464 ≤ (priceAt (w k (number.symm M).val) i : ℚ) * d.factorial := by
  obtain ⟨p,hp,h⟩ := ok
  have v := h k (Nat.le_add_right _ _)
  rw [Nat.add_sub_cancel_left] at v
  refine receipt_weight rows (p:=p) ?_ v
  intro s
  rw [flag_decode]
  exact hp _ s.isLt

#print axioms load_weight
end Coins.Visits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
