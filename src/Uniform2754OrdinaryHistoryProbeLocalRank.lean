import Uniform2754OrdinaryHistoryProbeRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

set_option maxHeartbeats 350000

def owning : Probe → Fin 11
  | .early i _ | .later i _ => ⟨min (i/4) 10,by omega⟩
  | _ => 0

variable (k : Fin 3) (j : ℕ) (r a : Ticket) (u v : Vector11)
theorem readRank (i : ℕ) (e : u ⟨min (i/4) 10,by omega⟩ = v ⟨min (i/4) 10,by omega⟩) :
    Event.digits (reticket a u) i = Event.digits (reticket a v) i := by
  simp only [Event.digits,reread,Paths.ordinary]
  split
  · rename_i h
    have f : (⟨min (i/4) 10,by omega⟩:Fin 11) = ⟨i/4,h⟩ := by ext;dsimp;omega
    rw [f] at e
    rw [e]
  rfl

theorem sameRoute {a b : Ticket} (h : a.1=b.1) :
    Event.path k a = Event.path k b ∧ solo k a = solo k b := by
  obtain ⟨x,u⟩ := a
  obtain ⟨y,v⟩ := b
  change x=y at h
  subst y
  exact ⟨rfl,rfl⟩

theorem readDirect (i : ℕ) (e : u ⟨min (i/4) 10,by omega⟩ = v ⟨min (i/4) 10,by omega⟩) :
    directBit k r (reticket a u) i ↔ directBit k r (reticket a v) i := by
  have s : solo k (reticket a u) = solo k (reticket a v) := (sameRoute k (a:=reticket a u) (b:=reticket a v) rfl).2
  unfold directBit Direct GoodSend
  rw [s]
  simp only [readRank a u v i e]
  <;> rfl

theorem rankLocal (q : Probe) (e : u (owning q) = v (owning q)) :
    probe k j r (reticket a u) q ↔ probe k j r (reticket a v) q := by
  have s : solo k (reticket a u) = solo k (reticket a v) := (sameRoute k (a:=reticket a u) (b:=reticket a v) rfl).2
  have t : Event.path k (reticket a u) = Event.path k (reticket a v) := (sameRoute k (a:=reticket a u) (b:=reticket a v) rfl).1
  cases q with
  | early i b => rw [probe,probe,readDirect k r a u v i e,t]
  | later i ys => rw [probe,probe,readDirect k r a u v i e,s]
  | last i => simp only [probe,Event.terminal,Event.last,reread,t]
  | cover z => rw [probe,probe,s]

#print axioms rankRefresh
#print axioms rankLocal
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
