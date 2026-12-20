import Uniform2754IncompletePrefixDegreeColumns
import Uniform2754IncompletePrefixReuseBasis
import Uniform2754IncompletePrefixMix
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
namespace Stem.Layout

def DegreePrice (d : ↥(catalog j k L q)) (s : Finset Spot) (w : ℕ → ℚ) :=
  ∃ (u : Fin q → Spot) (B : Spot → ℚ), (∀ z, 0 ≤ B z) ∧
    (∀ i ∈ (plain d).old, ∑ z ∈ s, flat d i z ≤ B (u i)) ∧
    ∀ e ∈ range (q+1-s.card), (1/2:ℚ)^(plan d).pattern.bits *
      SheetMass.reuse B (degreeBasis s.card (plan d).pattern.degree e) ((plain d).old.map u) s.card ≤ w e

theorem degreePrice (D : Ledger q) (M : ℕ → ℚ≥0) (p : ℚ≥0)
    (stored : ∀ m ≤ q, D.moment m ≤ M m) (d : ↥(catalog j k L q)) (s : Finset Spot)
    {a : ℚ} {w : ℕ → ℚ} (pos : 0 ≤ a) (cap : DegreePrice d s w) :
    (1/2:ℚ)^(plan d).pattern.bits * (D.moment (plan d).pattern.degree * columns (flat d) s) ≤
      mixed M p q s.card a w := by
  obtain ⟨u,B,nn,le,top⟩ := cap
  have lim := degreeColumns D M stored d s u B nn le
  rw [reuseBasis] at lim
  refine (mul_le_mul_of_nonneg_left lim (by positivity)).trans ?_
  unfold mixed
  refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg pos (by positivity)))
  rw [mul_sum]
  refine sum_le_sum fun e he => ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (top e he) (by positivity)

#print axioms degreePrice
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
