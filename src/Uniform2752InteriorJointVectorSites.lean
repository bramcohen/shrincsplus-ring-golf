import Uniform2752InteriorJointObservedBlock

/-! JointVectorSites2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
open Finset Contacts Paths Batch Law
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 20000
variable {q : ℕ} (k : Fin 3)

def rerank (x : Ticket) (u : Vector11) : Ticket :=
  (splitVector k).symm ((splitVector k x).1,u)

theorem rankCore (x : Ticket) (u : Vector11) :
    (draw k (rerank k x u)).1 = (draw k x).1 :=
  congrArg (fun z : NonVector k × Vector11 => z.1.1)
    ((splitVector k).apply_symm_apply ((splitVector k x).1,u))

theorem rankDigits (x : Ticket) (u : Vector11) :
    (splitRanks (rerank k x u).2).1 = u :=
  congrArg Prod.snd ((splitVector k).apply_symm_apply ((splitVector k x).1,u))

theorem rankSite (x : Ticket) (u : Vector11) (s : ℕ) (hs : s ≤ 44) :
    Helpers.site k (rerank k x u) s = Helpers.site k x s := by
  have e : (Event.path k (rerank k x u)).site s = (Event.path k x).site s := by
    rw [← drawSite k _ s hs,← drawSite k x s hs,rankCore]
  exact congrArg Fin.val e

theorem rankTurn (x : Ticket) (u : Vector11) (s : ℕ) (hs : s < 44) :
    Event.turn (rerank k x u) s = Event.turn x s := by
  rw [← sameDir k _ s hs,← sameDir k x s hs,rankCore]

variable (a : Bucket q) (r : Ticket) (v : Fin q → Vector11) (w : Vector11)
local notation "A" => (fun i => rerank k (a i) (v i))
local notation "R" => rerank k r w

theorem rankSplit :
    (splitAll k q).symm ((splitAll k q (a,r)).1,v,w) = (A,R) := rfl

theorem rankCenters (s : ℕ) (hs : s ≤ 44) :
    centersAt k A R s = centersAt k a r s := by
  ext l
  simp only [centersAt,mem_filter,rankSite k _ _ s hs]

theorem rankArrive (s : ℕ) (hs : s < 44) :
    arrive k A R s = arrive k a r s := by
  rw [enter,enter k a r,rankCenters k a r v w _ hs,rankCenters k a r v w s hs.le]

#print axioms rankCore
#print axioms rankDigits
#print axioms rankSite
#print axioms rankTurn
#print axioms rankSplit
#print axioms rankCenters
#print axioms rankArrive
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History.Sites
