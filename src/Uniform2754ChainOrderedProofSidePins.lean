import Uniform2754ChainOrderedProofCondition

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

variable {k : Fin 3} {n j : ℕ} {m : Fin 9} {g : List Tile}

/-- Put the marked helpers first. The remaining coordinates are free. -/
def markerBox (k : Fin 3) (r : Ticket) (j n : ℕ) (g : List Tile) : Box n :=
  fun i y => if h : i.val < g.length then
    Reentry.Uniform2754.HighSource.occupied k r j (g.get ⟨i.val,h⟩) y else True

variable (k : Fin 3) (r : Ticket) (j : ℕ) (h : g.length ≤ n)

include h in
theorem pin_positions (b : Bucket n) :
    Reentry.Uniform2754.HighSource.history (markerBox k r j n g) b ↔
      ∀ i, Reentry.Uniform2754.HighSource.occupied k r j (g.get i) (b (Fin.castLE h i)) := by
  constructor
  · intro p i
    have a := p (Fin.castLE h i)
    simpa only [markerBox,Fin.val_castLE,dif_pos i.isLt] using a
  · intro p i
    unfold markerBox
    split
    · rename_i hi
      exact p ⟨i.val,hi⟩
    · trivial

theorem pin_mass (h : g.length ≤ n) :
    probability (Reentry.Uniform2754.HighSource.history (markerBox k r j n g)) = probability (markers k r j g) := by
  rw [double h]
  apply congrArg avg
  funext X
  have he : (fun Y => Reentry.Uniform2754.HighSource.history (markerBox k r j n g) (splice h X Y)) =
      fun _ => markers k r j g X := by
    funext Y
    apply propext
    rw [pin_positions k r j h]
    simp only [Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.first,markers]
  rw [he,probability,avgConst]

#print axioms pin_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
