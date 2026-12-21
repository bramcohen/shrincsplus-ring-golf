import Uniform2754OrderedGridNet
import Uniform2754OrderedExactBack
import Uniform2754OrderedTallyGrid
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

def exitSheet (u n c D : ℕ) (J : Window → TailTable) : Exact.Sheet where
  units := Packed.scale u 8 n D
  table := (page 8 n u (library n 8 c) J (fun _ _ _ _ _ => 0)).detailed

def rootValue (u n c D : ℕ) (J : Window → TailTable) :=
  Paired.starting u n false (Exact.values u n 8 (exitSheet u n c D J) 0)

theorem grid_of_table {e D : ℕ} (hi : p.val < 36) (J : Window → TailTable)
    (cover : ∀ w : Window, w.k+w.x+w.y+w.z ≤ e+1 →
      CoversCell (e+1) k p (m.val+3) w (Ending.bill (J w) D))
    (cost : Link.cellWeight k e p.val * Load.unitCap k *
      rootValue (Event.width k) (e+1) (p.val-32) D J ≤
      (EndTable.endTicks k.val (e+1) p.val m.val : ℚ) / 2^20) : GridFit k e p m := by
  let T := exitSheet (Event.width k) (e+1) (p.val-32) D J
  refine ⟨familyCode,Exact.values (Event.width k) (e+1) 8 T,
    Exact.rows _ _ _ _ (widthOK k),?_,cost⟩
  intro i j g w h tag
  have hw := h.size
  rw [Fintype.card_fin] at hw
  change _ ≤ Exact.values (Event.width k) (e+1) (8 : Fin 11) T (8 : Fin 11).val i j w
  rw [Exact.final_value]
  exact cellPage (c:=p.val-32) (widthOK k) le_rfl (by omega)
    (cover w hw) (fun _ _ _ _ _ => 0) i j h tag

#print axioms grid_of_table
end
end Uniform2754.PriceBridge.OrderedReserve
