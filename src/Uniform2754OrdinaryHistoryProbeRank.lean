import Uniform2754OrdinaryHistoryProbeRecur
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

set_option maxHeartbeats 260000

def reticket (a : Ticket) (u : Vector11) : Ticket :=
  (a.1,Paths.splitRanks.symm (u,(Paths.splitRanks a.2).2))

theorem reread (a : Ticket) (u : Vector11) :
    Paths.splitRanks (reticket a u).2 = (u,(Paths.splitRanks a.2).2) :=
  Paths.splitRanks.apply_symm_apply (u,(Paths.splitRanks a.2).2)

def exchangeRanks : Ticket × Vector11 ≃ Ticket × Vector11 where
  toFun y := (reticket y.1 y.2,(Paths.splitRanks y.1.2).1)
  invFun y := (reticket y.1 y.2,(Paths.splitRanks y.1.2).1)
  left_inv y := by simp only [reticket,Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv y := by simp only [reticket,Equiv.apply_symm_apply,Prod.mk.eta,Equiv.symm_apply_apply]

theorem rankRefresh (F : Ticket → ℚ) :
    avg F = avg fun a => avg fun u => F (reticket a u) := by
  have e := avgCongr exchangeRanks (fun z => F z.1)
  rw [avgProd (A:=Ticket) (B:=Vector11),avgProd (A:=Ticket) (B:=Vector11)] at e
  have : Nonempty Vector11 := ⟨fun i => ⟨0,(Paths.limits i.val).1⟩⟩
  simp_rw [avgConst] at e
  exact e


#print axioms rankRefresh
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
