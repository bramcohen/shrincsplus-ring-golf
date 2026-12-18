import Uniform2754OrdinaryHistoryProbeRoutes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000




variable {n : ℕ} (k : Fin 3) (x : Routes n)
def guardMask (target : Fin 255) (h : Fin n) (u : Fin 255) : Panel.Mask :=
  fun d => Masks.supplies
    (Event.terminal k (grow (x.1 h,u) (fun i => ⟨0,(Paths.limits i.val).1⟩)))
    (Event.terminal k (grow (x.2,target) (fun i => ⟨0,(Paths.limits i.val).1⟩))) d

def lastRoll :=
  avg fun target => Panel.iterate (fun _ => False) n (guardMask k x target) (fun _ => False)

theorem endMask (w : Ends n) :
    terminalPass k x w ↔ Panel.finished (fun _ => False)
      (fun d => False ∨ ∃ h,guardMask k x w.2 h (w.1 h) d) := by
  rw [terminalPass,Masks.splitGuard]
  simp only [Panel.finished,not_false_eq_true,iff_true,false_or]
  rfl

theorem guardPrice : avg (fun z => Masks.ind (terminalPass k x z)) = lastRoll k x := by
  rw [avgProd,Paired.swapAvg,lastRoll]
  apply congrArg avg
  funext t
  rw [Panel.foldMasks]
  apply congrArg avg
  funext y
  rw [endMask]

def rollRate (j : ℕ) :=
  Masks.ind (firstSuccess k j x) * (∏ b,byMasks k j (skeleton x) b) * lastRoll k x

theorem panelTotal (j : ℕ) (hj : j<44) (n : ℕ) :
    occurrenceCost (deepAt j) k n =
    Load.unitCap k * avg (fun y : Routes n => rollRate k y j) := by
  rw [onlyRoutes k j hj]
  simp_rw [routeFee,routeInside,byMasksEq,guardPrice]
  rfl

#print axioms panelTotal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
