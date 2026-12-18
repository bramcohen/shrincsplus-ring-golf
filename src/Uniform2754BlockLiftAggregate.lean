import Uniform2754BlockLiftMiddle

namespace Alias29.U2754.BlockLift
open Finset
noncomputable section
set_option maxHeartbeats 480000
set_option maxRecDepth 3500
open scoped Classical

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Reentry.BlockCut
open Short2755.Primary.RootGame.Alias29.Paths
open _root_.Uniform2754.Block (Rank)
open Polynomial (C)
set_option exponentiation.threshold 3000
set_option linter.unusedSectionVars false

variable {R J T : Type} [CommSemiring R] [Fintype J] [DecidableEq J]
    (k : ℕ) (A : Finset (Fin 4)) (z : R) (t : Finset T)
    (aim : T → Rank) (new : T → J → Run) (newTag : T → J → Ranks) (u : T → R)

def middleSurviving (r : Fin 4) (v : Rank) :=
  mass (atFirst middleEnd r) (one middleEnd middleTags (vec 2 v) A z (fun _ => 1)) true

def lowRow (r : Fin 4) (c : ℕ) :=
  ∑ y ∈ t, middleSurviving A z r (aim y) ^ c *
    rest (new y) (newTag y) (vec 2 (aim y)) A z (u y)
def fullRow :=
  ∑ y ∈ t, ∑ x : Fin k → Middle, testRow middleEnd middleTags x (new y) (newTag y)
    (vec 2 (aim y)) A z (fun _ => 1) (u y)

theorem aggregate (ne : A.Nonempty) (h : ∀ y ∈ t, ∀ j, activation (new y j)) :
    fullRow k A z t aim new newTag u =
      lift 8 k (Fintype.card J) (earlyCount (A.min' ne) : R)
        (lowRow A z t aim new newTag u (A.min' ne)) := by
  unfold fullRow
  let r := A.min' ne
  let b := fun y => middleSurviving A z r (aim y)
  let m := fun y => rest (new y) (newTag y) (vec 2 (aim y)) A z (u y)
  refine Eq.trans ?_ (summed t 8 k (Fintype.card J) (earlyCount r : R) b m)
  apply sum_congr rfl
  intro y hy
  rw [run_lift _ _ _ _ _ _ _ _ _ _ (h y hy) ne,Fintype.card_fin,middleEarly]
  rfl
theorem small_pairs :
    (∑ d ∈ range 6, min (12+1) (8-d)) = 33 ∧
    (∑ d ∈ range 6, ∑ m ∈ range (d+1), min (m+1) 2 * min (12+1) (8-d)) = 163 := by
  decide +kernel
#print axioms aggregate
#print axioms small_pairs

end
end Alias29.U2754.BlockLift

