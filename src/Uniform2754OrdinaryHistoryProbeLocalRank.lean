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
variable (k : Fin 3) (j : ℕ) (r a : Ticket) (u v : Vector11)
theorem sameRoute {a b : Ticket} (h : a.1=b.1) :
  Event.path k a = Event.path k b ∧ solo k a = solo k b := by
 obtain ⟨x,u⟩ := a
 obtain ⟨y,v⟩ := b
 change x=y at h
 subst y
 exact ⟨rfl,rfl⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
