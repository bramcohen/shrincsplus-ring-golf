import Uniform2754OrderedKeptShapes
import Uniform2754OrderedRouteBounds
import Uniform2754ChainRepairPhysicalPass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open _root_.Uniform2754.PriceBridge.OrderedReserve (Schedule discard)
open OrbitLimits.Suffix.AnyCut.Forest.Physical
open Cover

theorem template_fits {g : List Tile} {h m : ℕ} (hg : g ∈ templates h m) :
    g.length = m ∧ OrbitLimits.Suffix.AnyCut.Forest.Physical.fits g := by
  obtain ⟨len,bounds⟩ := route_bounds (min_le_left h (m-1)) (List.mem_toFinset.mp hg)
  refine ⟨len,?_⟩
  intro z hz
  obtain ⟨b,a⟩ := bounds z hz
  exact ⟨by omega,a⟩

variable (S : Schedule) (k : Fin 3) (n j : ℕ) (m : Fin 9) (y : Ticket) (g : List Tile)

def keptDraw (h : g.length ≤ n) (X : Bucket g.length) (Y : Bucket (n-g.length)) :=
  continueCost k y j g h X Y ∧ kept S k n j m y (splice h X Y)

theorem shape_eq (legal : OrbitLimits.Suffix.AnyCut.Forest.Physical.fits g) (h : g.length ≤ n) :
    shapePrice S k n j m y g = (n.descFactorial g.length : ℚ) *
      avg (fun X => probability (keptDraw S k n j m y g h X)) := by
  rw [shapePrice,dif_pos h,double h]
  congr 1
  apply congrArg avg
  funext X
  apply congrArg probability
  funext Y
  unfold fixedKept keptDraw
  exact propext (and_congr (spliceDecomp h legal) Iff.rfl)

#print axioms shape_eq
#print axioms template_fits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
