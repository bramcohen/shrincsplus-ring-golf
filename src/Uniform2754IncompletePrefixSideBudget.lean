import Uniform2754IncompletePrefixSideReplay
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
variable (D : Cover.Band Spot) (tiles : Finset Spot) (g stop : ℤ) (p : Spot → ℚ)

theorem replayNN (nn : ∀ z, 0 ≤ p z) (n : ℕ) (l r : ℤ) :
    0 ≤ sideReplay D tiles g stop p n l r :=
  (sum_nonneg fun xs _ => trailNN p nn xs).trans (replaySide D tiles g stop p nn n l r)

theorem replayMono (nn : ∀ z, 0 ≤ p z) (l r : ℤ) :
    Monotone (fun n => sideReplay D tiles g stop p n l r) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing l r with
  | zero =>
    rw [sideReplay,sideReplay]
    exact le_add_of_nonneg_right (sum_nonneg fun z _ =>
      mul_nonneg (nn z) (replayNN D tiles g stop p nn _ _ _))
  | succ n ih =>
    rw [sideReplay,sideReplay]
    exact add_le_add le_rfl (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih _ _) (nn z))

#print axioms replayMono
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
