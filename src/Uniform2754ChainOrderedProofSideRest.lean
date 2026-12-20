import Uniform2754ChainOrderedProofSideBoxes
import Uniform2754ChainOrderedProofSidePins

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

def sideBoxes (k : Fin 3) (n j : ℕ) (r : Ticket) (hi : j < 44) : Boxes n :=
  ((firstRule k n r j hi).both (suffixRule k n r j)).yes

def sidePrice (k : Fin 3) (n j : ℕ) (g : List Tile) (hi : j < 44) (r : Ticket) : ℚ :=
  if g.length ≤ n then
    conditionalPrice (markerBox k r j n g) (sideBoxes k n j r hi)
  else 0

theorem side_nonneg (k : Fin 3) (n j : ℕ) (g : List Tile) (hi : j < 44) (r : Ticket) :
    0 ≤ sidePrice k n j g hi r := by
  unfold sidePrice
  split
  · exact conditional_nn _ _
  · exact le_rfl

theorem side_eq (k : Fin 3) (n j : ℕ) (hi : j < 44) (legal : Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.fits g) (r : Ticket) :
    sidePrice k n j g hi r = rest k n j g r := by
  unfold sidePrice rest
  by_cases h : g.length ≤ n
  · rw [if_pos h,dif_pos h]
    have fam : exactFamily (sideBoxes k n j r hi) (sides k r j) :=
      ((firstRule k n r j hi).both (suffixRule k n r j)).pass
    rw [conditional_eq _ fam,pin_mass k r j h]
    have e : (fun b => sides k r j b ∧ Reentry.Uniform2754.HighSource.history (markerBox k r j n g) b) =
        fixedRole k r j g (Fin.castLEEmb h) := by
      funext b
      rw [pin_positions k r j h]
      rfl
    rw [e,double h]
    apply congrArg (fun w : ℚ => w / probability (markers k r j g))
    apply congrArg avg
    funext X
    apply congrArg probability
    funext Y
    exact propext (spliceDecomp h legal)
  · rw [if_neg h,dif_neg h]

#print axioms side_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
