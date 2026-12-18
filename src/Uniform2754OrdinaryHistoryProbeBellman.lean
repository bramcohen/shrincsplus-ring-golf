import Uniform2754OrdinaryHistoryProbeFactors
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Factors
variable (F : Factors) (k : Fin 3)
def pastWords (n : ℕ) (c : Core k) :=
  ∏ b ∈ beforeWords n,F.band k c b

def partialCost (n : ℕ) (G : Site → ℚ) :=
  avg fun c : Core k => F.pastWords k n c * G ((routeOf k c).site (4*n))

theorem peel (i : Fin 11) (G : Site → ℚ) :
    F.partialCost k (i.val+1) G = F.partialCost k i.val (F.via i G) := by
  unfold partialCost
  rw [refresh k i]
  apply congrArg avg
  funext c
  rw [via,←avgTimes]
  apply congrArg avg
  funext v
  have e : beforeWords (i.val+1) = insert i (beforeWords i.val) := by
    ext a
    simp only [beforeWords,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff]
    omega
  have h : F.pastWords k i.val (redraw k i c v) = F.pastWords k i.val c :=
    prod_congr rfl (fun a ha => F.older k i c v (mem_filter.mp ha).2)
  have g : F.pastWords k (i.val+1) (redraw k i c v) =
      F.band k (redraw k i c v) i * F.pastWords k i.val c := by
    rw [←h,pastWords,pastWords,e,prod_insert (by simp [beforeWords])]
  rw [g,band,show 4*(i.val+1)=4*i.val+4 by omega,throughEq k i _ 4 le_rfl,
    recover,redrawPos _ _ _ _ _ le_rfl]
  ring

def tableStep : ℕ → Site → ℚ
  | 0 => F.finalSite
  | n+1 => F.via ⟨10-n,by omega⟩ (tableStep n)

theorem backwards (n : ℕ) (hn : n ≤ 11) :
    F.partialCost k (11-n) (F.tableStep n) = F.factorCore k := by
  induction n with
  | zero =>
    have h : beforeWords 11 = univ := by ext a;simp [beforeWords]
    simp only [partialCost,pastWords,Nat.sub_zero,h,tableStep,factorCore]
  | succ n ih =>
    rw [tableStep,show 11-(n+1)=10-n by omega,←peel F k ⟨10-n,by omega⟩]
    have e : (⟨10-n,by omega⟩:Fin 11).val+1=11-n := by dsimp;omega
    rw [e]
    exact ih (by omega)

theorem dpPrice : F.factorCore k =
    avg (fun x => F.tableStep 11 (startVertex k x)) := by
  rw [←backwards F k 11 le_rfl,partialCost,avgProd]
  apply congrArg avg
  funext x
  change avg (fun y : Bits 44 => F.pastWords k 0 (x,y) * F.tableStep 11 (startVertex k x)) = _
  simp [pastWords,beforeWords,avgConst]

#print axioms peel
#print axioms dpPrice
end Factors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
