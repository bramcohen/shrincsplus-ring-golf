import Uniform2754IncompleteSideArcs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

namespace Backward

theorem scaledBill (S : Finset ℤ) (l r : ℤ → ℕ) {scale : ℕ} (pos : 0 < scale)
    {cap : ℚ} (bound : ((∑ y ∈ S, l y * r y : ℕ) : ℚ) ≤ cap * (scale : ℚ)^2) :
    ∑ y ∈ S, ((l y : ℚ) / scale) * ((r y : ℚ) / scale) ≤ cap := by
  have h : (0:ℚ) < scale := by exact_mod_cast pos
  simp only [div_mul_div_comm,←sum_div]
  apply (div_le_iff₀ (mul_pos h h)).mpr
  simpa only [Nat.cast_sum,Nat.cast_mul,pow_two] using bound

#print axioms scaledBill
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
