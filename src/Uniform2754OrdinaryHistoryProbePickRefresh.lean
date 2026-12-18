import Uniform2754OrdinaryHistoryProbePickItemized
import Uniform2754OrdinaryHistoryProbeSwap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Pool

def quadIso : Quad ≃ Bits 4 where
  toFun y i := y.val[i.val]?.getD false
  invFun v := ⟨[v 0,v 1,v 2,v 3],(Tree.memWords _ _).mpr rfl⟩
  left_inv y := Subtype.ext (firstFour _ y.property)
  right_inv v := by funext i;fin_cases i <;> rfl

theorem redrawPath (k : Fin 3) (c : Core k) (y z : Quad) :
    routeOf k (redraw k 10 (redraw k 9 c (quadIso y)) (quadIso z)) =
      futurePath (routeOf k c) y z false false := by
  let t := redraw k 10 (redraw k 9 c (quadIso y)) (quadIso z)
  have h : (routeOf k t).dir = (futurePath (routeOf k c) y z false false).dir := by
    funext i
    by_cases lo : i<36
    · have u := redrawPast k 10 (redraw k 9 c (quadIso y)) (quadIso z) i (by change i<40;omega)
      rw [show (routeOf k t).dir i = _ from u,redrawPast k 9 c (quadIso y) i lo]
      simp only [futurePath,if_pos lo]
    by_cases hi : i<44
    · by_cases mid : i<40
      · have a : i/4=(10:Fin 11).val → False := by change i/4=10 → False;omega
        have b : i/4=(9:Fin 11).val := by change i/4=9;omega
        have f : i%4=i-36 := by omega
        simp only [t,routeOf,redraw,dif_pos hi,if_neg a,if_pos b,futurePath,
          if_neg lo,if_pos mid,quadIso,Equiv.coe_fn_mk,f]
      have b : i/4=(10:Fin 11).val := by change i/4=10;omega
      have f : i%4=i-40 := by omega
      simp only [t,routeOf,redraw,dif_pos hi,if_pos b,futurePath,
        if_neg lo,if_neg mid,if_pos hi,quadIso,Equiv.coe_fn_mk,f]
    simp only [routeOf,dif_neg hi,futurePath,if_neg lo,if_neg (by omega : ¬ i<40),
      if_neg hi,ite_self]
  exact congrArg (fun d : ℕ → Bool =>
    (⟨Nat.rec (motive:=fun _ => Site) ((routeOf k c).site 0) (fun j x => step x (d j)),d,
      fun _ => rfl⟩ : Path)) h

theorem refreshTail (k : Fin 3) (F : Path → ℚ) :
    (Reentry.avg fun c : Core k => F (routeOf k c)) =
    (Reentry.avg fun c : Core k => mean2 (fun y z => F (futurePath (routeOf k c) y z false false))) := by
  rw [refresh k 10,refresh k 9]
  apply congrArg Reentry.avg
  funext c
  unfold mean2
  rw [avgCongr quadIso.symm]
  apply congrArg Reentry.avg
  funext y
  rw [avgCongr quadIso.symm]
  apply congrArg Reentry.avg
  funext z
  exact congrArg F (redrawPath k c y z)

#print axioms refreshTail
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
