import Uniform2754ChainOrderedProofLateHybrid
import Uniform2754ChainOrderedProofSideRates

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

/-- This schedule is determined by integer counts of individual tickets.
Comparing its price with a proposed table is a separate obligation. -/
def countedSchedule (k : Fin 3) (n j : ℕ) (m : Fin 9) (hi : j < 44) : LateSchedule where
  depth := windowSize j
  price := targetRate k n j hi
  ceiling := worstRate k n j m hi
  nonneg g _ := fibre_nn _ (side_nonneg k n j g hi)
  ceiling_nn := worst_nn k n j m hi

theorem fibre_window (k : Fin 3) (a d : ℕ) (v : Ticket → ℚ) :
    byWindow k a d v (fun b => fibrePrice (fun r => read (Event.path k r) a d = b) v) := by
  intro b
  let P := fun r => read (Event.path k r) a d = b
  apply le_of_eq
  apply Eq.trans _ ((fibre_exact P v).trans _)
  · apply congrArg avg
    funext r
    by_cases h : P r <;> simp only [P] at * <;> simp [h]
  · apply congrArg avg
    funext r
    by_cases h : P r <;> simp only [P] at *

theorem counted_fits (k : Fin 3) (n j : ℕ) (m : Fin 9) (hi : j < 44) :
    (countedSchedule k n j m hi).fitsRest k n j m := by
  intro g hg
  have legal : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.fits g := (mem_filter.mp hg).2.1
  have he : rest k n j g = sidePrice k n j g hi :=
    funext fun r => (side_eq k n j hi legal r).symm
  rw [he]
  split
  · constructor
    · change j+1+windowSize j g ≤ 46
      unfold windowSize
      omega
    · exact fibre_window k (j+1) (windowSize j g) (sidePrice k n j g hi)
  · exact worst_ge hi hg

theorem counted_late (lo : 11 ≤ j) (hi : j ≤ 25) (small : m.val ≤ 5) :
    Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n j m ≤
      Load.unitCap k * (countedSchedule k n j m (by omega)).total n m :=
  LateSchedule.physical_late _ lo hi small (counted_fits k n j m _)

#print axioms counted_fits
#print axioms counted_late
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
