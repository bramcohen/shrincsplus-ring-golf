import Uniform2754OrdinaryHistorySplitThree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
variable {H : Type} (p : Tapes H) (w : Path) (u : H → ℕ → ℕ) (v : ℕ → ℕ)
def branchHit (h : H) : List Bool → ℕ → Site → Prop
 | [],_,_ => False
 | b::xs,t,x => Pair (p.pos h t) (step x b) ∨ branchHit h xs (t+1) (step x b)
theorem prefixPass {i : ℕ} (hi : i<44)
  (h : Direct p w u v i ∨ Immediate p w i) : Valid p w u v i := by
 rcases h with (a|a)|a
 · exact Or.inl (visitedJoined p _ _ _ a)
 · exact Or.inr a
 left
 rw [show 45-i=44-i+1 by omega,Contacts.Joined]
 intro b
 obtain ⟨h,e⟩ := a b
 exact joinedPair p _ e
#print axioms prefixPass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
