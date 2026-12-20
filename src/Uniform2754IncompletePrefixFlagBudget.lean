import Uniform2754IncompletePrefixFlagReplay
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
    (F G : Spot → ℚ) (f : Flags → ℚ)

theorem flagReplayNN (hF : ∀ z, 0 ≤ F z) (hG : ∀ z, 0 ≤ G z)
    (hf : ∀ i, 0 ≤ f i) (n : ℕ) (l r : ℤ) (i : Flags) :
    0 ≤ flagReplay D tiles g stop F G f n l r i :=
  (sum_nonneg fun xs _ => flagTrailNN hF hG hf xs i).trans
    (flagRoutes D tiles g stop F G f hF hG hf n l r i)

theorem flagReplayMono (hF : ∀ z, 0 ≤ F z) (hG : ∀ z, 0 ≤ G z)
    (hf : ∀ i, 0 ≤ f i) (l r : ℤ) (i : Flags) :
    Monotone (fun n => flagReplay D tiles g stop F G f n l r i) := by
  have nn := flagReplayNN D tiles g stop F G f hF hG hf
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing l r i with
  | zero =>
    rw [flagReplay,flagReplay]
    refine le_add_of_nonneg_right (sum_nonneg fun z _ => ?_)
    refine add_nonneg (mul_nonneg (hF z) (nn _ _ _ _)) ?_
    split
    · exact le_rfl
    exact mul_nonneg (hG z) (nn _ _ _ _)
  | succ n ih =>
    rw [flagReplay,flagReplay]
    refine add_le_add le_rfl (sum_le_sum fun z _ => ?_)
    refine add_le_add (mul_le_mul_of_nonneg_left (ih _ _ _) (hF z)) ?_
    split
    · exact le_rfl
    exact mul_le_mul_of_nonneg_left (ih _ _ _) (hG z)

#print axioms flagReplayMono
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
