import Uniform2754IncompleteSideStates
import Uniform2754IncompletePrefixDegreeSides
import Uniform2754IncompletePrefixFlagSides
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

def flagStep (F G : Spot → ℚ) (z : Spot) (v : Flags → ℚ) (a : Flags) :=
  F z * v a + if edgeFlag z ∈ a then 0 else G z * v (insert (edgeFlag z) a)

def degreeStep (m : ℕ) (B : Spot → ℚ) (z : Spot) (v : ℕ → ℚ) (i : ℕ) :=
  if m ≤ z.1 then v (i+1) + B z * v i else 0

theorem flagOrder {F G : Spot → ℚ} (hF : ∀ z, 0 ≤ F z) (hG : ∀ z, 0 ≤ G z)
    (z : Spot) : Monotone (flagStep F G z) := by
  intro u v h a
  unfold flagStep
  refine add_le_add (mul_le_mul_of_nonneg_left (h a) (hF z)) ?_
  split
  · exact le_rfl
  exact mul_le_mul_of_nonneg_left (h _) (hG z)

theorem degreeOrder (m : ℕ) {B : Spot → ℚ} (hB : ∀ z, 0 ≤ B z) (z : Spot) :
    Monotone (degreeStep m B z) := by
  intro u v h i
  unfold degreeStep
  split
  · exact add_le_add (h _) (mul_le_mul_of_nonneg_left (h i) (hB z))
  exact le_rfl

variable (D : Cover.Band Spot) (tiles : Finset Spot) (g stop : ℤ)

theorem scanFlags (F G : Spot → ℚ) (f : Flags → ℚ) (n : ℕ) (l r : ℤ) :
    flagReplay (D.side stop) tiles g stop F G f n l r =
      scan D tiles g stop (flagStep F G) f n l r := by
  induction n generalizing l r with
  | zero => funext a; simp only [flagReplay,scan]
  | succ n ih =>
    funext a
    rw [flagReplay,scan]
    simp only [flagStep,ih]
    rfl

theorem scanDegrees (m : ℕ) (B : Spot → ℚ) (f : ℕ → ℚ) (n : ℕ) (l r : ℤ) :
    degreeReplay (D.side stop) tiles g stop m B f n l r =
      scan D tiles g stop (degreeStep m B) f n l r := by
  induction n generalizing l r with
  | zero => funext i; simp only [degreeReplay,scan]
  | succ n ih =>
    funext i
    rw [degreeReplay,scan]
    simp only [degreeStep,ih]
    rfl

#print axioms scanFlags
#print axioms scanDegrees
end Backward
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
