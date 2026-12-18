import Uniform2754OrdinaryHistoryProbeVia
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


variable (k : Fin 3) (r : Ticket) (D : Finset Atom)
def beforeWords (n : ℕ) := univ.filter fun b : Fin 11 => b.val < n
def pastWords (n : ℕ) (c : Core k) :=
  ∏ b ∈ beforeWords n,clearRate k r D (routeOf k c) b

def partialCost (n : ℕ) (F : Site → ℚ) :=
  avg fun c : Core k => pastWords k r D n c * F ((routeOf k c).site (4*n))

theorem peel (i : Fin 11) (F : Site → ℚ) :
    partialCost k r D (i.val+1) F = partialCost k r D i.val (via k i r D F) := by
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
  have h : pastWords k r D i.val (redraw k i c v) = pastWords k r D i.val c :=
    prod_congr rfl (fun a ha => older k i c r D v (mem_filter.mp ha).2)
  have g : pastWords k r D (i.val+1) (redraw k i c v) =
      clearRate k r D (routeOf k (redraw k i c v)) i * pastWords k r D i.val c := by
    rw [←h,pastWords,pastWords,e,prod_insert (by simp [beforeWords])]
  rw [g,rateAt,show 4*(i.val+1)=4*i.val+4 by omega,throughEq k i _ 4 le_rfl,
    recover,redrawPos _ _ _ _ _ le_rfl]
  ring

def tableStep : ℕ → Site → ℚ
  | 0 => clearEnd k r D
  | n+1 => via k ⟨10-n,by omega⟩ r D (tableStep n)

theorem backwards (n : ℕ) (hn : n ≤ 11) :
    partialCost k r D (11-n) (tableStep k r D n) = corePrice k r D := by
  induction n with
  | zero =>
    have h : beforeWords 11 = univ := by ext a;simp [beforeWords]
    simp only [partialCost,pastWords,Nat.sub_zero,h,tableStep,corePrice]
    <;> rfl
  | succ n ih =>
    rw [tableStep,show 11-(n+1)=10-n by omega,←peel k r D ⟨10-n,by omega⟩]
    have e : (⟨10-n,by omega⟩:Fin 11).val+1=11-n := by dsimp;omega
    rw [e]
    exact ih (by omega)

def startVertex (k : Fin 3) (x : Fin (Event.width k)) : Site :=
  ⟨x.val,lt_of_lt_of_le x.isLt ((Event.limits k).2.trans (by decide))⟩

theorem dpPrice : corePrice k r D =
    avg (fun x => tableStep k r D 11 (startVertex k x)) := by
  rw [←backwards k r D 11 le_rfl,partialCost,avgProd]
  apply congrArg avg
  funext x
  change avg (fun y : Bits 44 => pastWords k r D 0 (x,y) * tableStep k r D 11 (startVertex k x)) = _
  simp [pastWords,beforeWords,avgConst]

#print axioms peel
#print axioms dpPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
