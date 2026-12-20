import Uniform2754ChainOrderedProofSideRest
import Uniform2754ChainOrderedProofSideMean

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

/-- At most the remaining ticket bits. On late templates there are
enough bits for one more than the greatest marker age. -/
def windowSize (j : ℕ) (g : List Tile) :=
  min (46-(j+1)) (g.toFinset.sup fun z => z.1+1)

def targetRate (k : Fin 3) (n j : ℕ) (hi : j < 44)
    (g : List Tile) (b : Bits (windowSize j g)) :=
  fibrePrice (fun r => read (Event.path k r) (j+1) (windowSize j g) = b)
    (sidePrice k n j g hi)

def scheduleValues (k : Fin 3) (n j : ℕ) (m : Fin 9) (hi : j < 44) : Finset ℚ :=
  insert 0 ((filtered k n j m).image fun g => avg (sidePrice k n j g hi))

def worstRate (k : Fin 3) (n j : ℕ) (m : Fin 9) (hi : j < 44) :=
  (scheduleValues k n j m hi).max' ⟨0, mem_insert_self _ _⟩

theorem worst_ge (hi : j < 44) (hg : g ∈ filtered k n j m) :
    avg (sidePrice k n j g hi) ≤ worstRate k n j m hi :=
  le_max' (scheduleValues k n j m hi) _ (mem_insert_of_mem (mem_image_of_mem (fun a => avg (sidePrice k n j a hi)) hg))

theorem worst_nn (k : Fin 3) (n j : ℕ) (m : Fin 9) (hi : j < 44) :
    0 ≤ worstRate k n j m hi := le_max' _ _ (mem_insert_self _ _)

#print axioms worst_ge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
