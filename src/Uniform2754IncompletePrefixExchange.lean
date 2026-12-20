import Uniform2754IncompletePrefixColumn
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
namespace Stem
variable {ι : Type} [Fintype ι] {C : ℚ} {S : Finset (Finset Spot)}

def totalColumn (u : ι → Stem q) (w : ι → ℚ≥0) (p : ι → Fin q → Spot → ℚ)
    (s : Finset Spot) : ℚ :=
  ∑ i, (w i : ℚ) * ((u i).mass * columns (p i) s)

theorem exchange (u : ι → Stem q) (w : ι → ℚ≥0) (p : ι → Fin q → Spot → ℚ)
    (R : Roots) (r : ℕ) (lim : ∀ s ∈ S, totalColumn u w p s ≤ C) :
    ∑ i, (w i : ℚ) * ((u i).mass * price S R (p i) r) ≤ C * ∑ s ∈ S, spotMarks R s r := by
  simp only [price,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun s hs => ?_
  have nn : 0 ≤ spotMarks R s r := by
    unfold spotMarks
    exact sum_nonneg fun _ _ => prod_nonneg fun _ _ => by unfold labelPrice; positivity
  have e := mul_le_mul_of_nonneg_right (lim s hs) nn
  simpa only [totalColumn,sum_mul,mul_assoc] using e

#print axioms exchange
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
