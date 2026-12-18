import Uniform2754OrdinaryHistoryProbeCore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (i : Fin 11) (c : Core k) (v : Bits 4)
def letter : Bits 4 := fun a => c.2 ⟨4*i.val + a.val,by omega⟩
def redraw : Core k :=
  (c.1,fun a => if a.val/4=i.val then v ⟨a.val%4,by omega⟩ else c.2 a)

theorem recover : letter k i (redraw k i c v) = v := by
  funext a
  unfold letter redraw
  dsimp only
  rw [if_pos (by omega : (4*i.val+a.val)/4=i.val)]
  exact congrArg v (Fin.ext (by dsimp;omega))

theorem twice : redraw k i (redraw k i c v) (letter k i c) = c := by
  refine Prod.ext rfl ?_
  funext a
  unfold redraw letter
  dsimp only
  split
  · exact congrArg c.2 (Fin.ext (by dsimp;omega))
  rfl

def switchWord : Core k × Bits 4 ≃ Core k × Bits 4 where
  toFun y := (redraw k i y.1 y.2,letter k i y.1)
  invFun y := (redraw k i y.1 y.2,letter k i y.1)
  left_inv y := by dsimp only;rw [twice,recover]
  right_inv y := by dsimp only;rw [twice,recover]

theorem refresh (F : Core k → ℚ) :
    avg F = avg (fun x : Core k => avg (fun v => F (redraw k i x v))) := by
  have e := avgCongr (switchWord k i) (fun z => F z.1)
  rw [avgProd (A:=Core k) (B:=Bits 4)] at e
  simp_rw [avgConst] at e
  rw [avgProd (A:=Core k) (B:=Bits 4)] at e
  exact e

theorem letterDir (a : Fin 4) :
    (routeOf k c).dir (4*i.val+a.val) = letter k i c a := by
  simp only [routeOf,dif_pos (by omega : 4*i.val+a.val<44)]
  rfl

theorem redrawPast (t : ℕ) (ht : t < 4*i.val) :
    (routeOf k (redraw k i c v)).dir t = (routeOf k c).dir t := by
  simp only [routeOf,dif_pos (by omega : t<44),redraw,if_neg (by omega : t/4≠i.val)]

theorem redrawPos (t : ℕ) (ht : t ≤ 4*i.val) :
    (routeOf k (redraw k i c v)).site t = (routeOf k c).site t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Path.follows,Path.follows,ih (by omega),redrawPast _ _ _ _ _ (by omega)]

#print axioms redrawPos
#print axioms refresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
