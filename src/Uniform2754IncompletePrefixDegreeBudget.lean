import Uniform2754IncompletePrefixDegreeReplay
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
variable (D : Cover.Band Spot) (tiles : Finset Spot) (g stop : ℤ)
    (m : ℕ) (B : Spot → ℚ) (f : ℕ → ℚ)

theorem degreeReplayNN (hb : ∀ z, 0 ≤ B z) (hf : ∀ i, 0 ≤ f i) (n : ℕ) (l r : ℤ) (i : ℕ) :
    0 ≤ degreeReplay D tiles g stop m B f n l r i :=
  (sum_nonneg fun xs _ => levelNN m B f hb hf xs i).trans
    (degreeRoutes D tiles g stop m B f hb hf n l r i)

theorem degreeReplayMono (hb : ∀ z, 0 ≤ B z) (hf : ∀ i, 0 ≤ f i) (l r : ℤ) (i : ℕ) :
    Monotone (fun n => degreeReplay D tiles g stop m B f n l r i) := by
  have nn := degreeReplayNN D tiles g stop m B f hb hf
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing l r i with
  | zero =>
    rw [degreeReplay,degreeReplay]
    refine le_add_of_nonneg_right (sum_nonneg fun z _ => ?_)
    split
    · exact add_nonneg (nn _ _ _ _) (mul_nonneg (hb z) (nn _ _ _ _))
    exact le_rfl
  | succ n ih =>
    rw [degreeReplay,degreeReplay]
    refine add_le_add le_rfl (sum_le_sum fun z _ => ?_)
    split
    · exact add_le_add (ih _ _ _) (mul_le_mul_of_nonneg_left (ih _ _ _) (hb z))
    exact le_rfl

#print axioms degreeReplayMono
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
