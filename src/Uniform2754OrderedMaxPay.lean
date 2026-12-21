import Uniform2754OrderedInventory
import Uniform2754OrderedTables
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Cell

def outgoing (w : Window) (n a h : ℕ) (flag : Bool) : Window :=
  let rem := min w.y (n-w.x-a)
  ⟨h,a-h,w.x,rem,if flag then 2 else 0,w.tx,if rem=0 then 0 else w.ty⟩

theorem out_eq (w : Window) (n a h : ℕ) (mask : Mask) :
    outgoing w n a h (decide (mask ≠ ∅)) = Single.projectedWindow w n a h mask := by
  simp [outgoing,Single.projectedWindow,Finset.nonempty_iff_ne_empty]

def entry (n : ℕ) (k : Fin 3) (p : Fin 44) (m D : ℕ) (w v : Window) (d : Key) :=
  ⌈Census.adjustedCost k p m w.tx (hist false (sizes n v d) (tiers d)) * (D : ℚ)⌉₊

def charges (n : ℕ) (k : Fin 3) (p : Fin 44) (m D : ℕ) (w : Window) : TailTable :=
  fun flag a h =>
    let v := outgoing w n a h flag
    (keys n w v).sup (entry n k p m D w v)

theorem covers (n : ℕ) (k : Fin 3) (p : Fin 44) (m : ℕ) {D : ℕ} (pos : 0 < D) (w : Window) :
    CoversCell n k p m w (bill (charges n k p m D w) D) := by
  intro mask a h y counts
  obtain ⟨d,hd,e⟩ := inventory counts
  rw [e,bill,flagged,charges,out_eq]
  apply (le_div_iff₀ (by positivity : (0:ℚ) < D)).mpr
  refine (Nat.le_ceil _).trans (Nat.cast_le.mpr ?_)
  exact Finset.le_sup (f:=entry n k p m D w _) hd

#print axioms covers
end Cell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Ending

namespace Uniform2754.PriceBridge.OrderedReserve
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Reentry
open Ordinary2754.Triple.Repair.Lag.Physical.Late
open Ordered.Census Paired.Forest.Single Paired.Forest.Single.Prefix
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Uniform2754.OrderedMenu
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 20000
variable {k : Fin 3} {n : ℕ} {p : Fin 44} {m : Fin 9}



open Paired Mixed Mixed.Ending


def highValue (k : Fin 3) (n : ℕ) (p : Fin 44) (m : Fin 9) (D : ℕ) :=
  rootValue (Event.width k) n (p.val-32) D (Ending.Cell.charges n k p (m.val+3) D)

theorem grid_by_value {e D : ℕ} (hi : p.val < 36) (pos : 0 < D)
    (cost : Link.cellWeight k e p.val * Load.unitCap k * highValue k (e+1) p m D ≤
      (EndTable.endTicks k.val (e+1) p.val m.val : ℚ) / 2^20) : GridFit k e p m :=
  grid_of_table hi (Ending.Cell.charges (e+1) k p (m.val+3) D)
    (fun w _ => Ending.Cell.covers _ _ _ _ pos w) cost

#print axioms grid_by_value
end
end Uniform2754.PriceBridge.OrderedReserve
