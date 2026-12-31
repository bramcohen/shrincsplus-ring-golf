import Uniform2754OrdinaryHistoryProbeMasks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
abbrev Thin := _root_.Alias29.Digest.Route × Fin 255
abbrev Bare (n : ℕ) := (Fin n → Thin) × Thin
variable {n : ℕ}
def thin (a : Ticket) : Thin := (a.1,(Paths.splitRanks a.2).2)
def grow (a : Thin) (u : Vector11) : Ticket :=
 (a.1,Paths.splitRanks.symm (u,a.2))
def stripAll (a : Roster n) : Bare n := (thin ∘ a.1,thin a.2)
def growAll (x : Bare n) (w : Panels n) : Roster n :=
 (fun h => grow (x.1 h) (fun i => (w i).1 h),grow x.2 (fun i => (w i).2))
def packedRoster (n : ℕ) : Roster n ≃ Bare n × Panels n where
 toFun a := (stripAll a,panelRead a)
 invFun x := growAll x.1 x.2
 left_inv a := by
  simp only [stripAll,growAll,panelRead,thin,grow,Function.comp_apply,
   Prod.mk.eta,Equiv.symm_apply_apply]
 right_inv x := by
  apply Prod.ext
  · simp only [growAll,stripAll,thin,grow,Function.comp_def,
     Equiv.apply_symm_apply,Prod.mk.eta]
  funext i
  simp only [panelRead,growAll,grow,Equiv.apply_symm_apply,Prod.mk.eta]
def zeroPanel (n : ℕ) : Panels n :=
 fun i => (fun _ => ⟨0,(Paths.limits i.val).1⟩,⟨0,(Paths.limits i.val).1⟩)
def fillBare (x : Bare n) := growAll x (zeroPanel n)
theorem changePanel (x : Bare n) (w : Panels n) :
  panelSet (fillBare x) w = growAll x w := by
 simp only [panelSet,fillBare,growAll,grow,reticket,Equiv.apply_symm_apply]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
