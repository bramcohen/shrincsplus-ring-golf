import Uniform2754IncompleteD1PinnedChoice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

variable {n j t : ℕ} {k : Fin 3} {x x' : Ticket} {y y' : Fin n → Ticket}
variable {b b' : Trace n j} {c : Choice n} {H : Conditions n}

theorem pinsEq (site : (Event.path k x).site t = (Event.path k x').site t)
    (dir : Event.turn x t = Event.turn x' t) (H : Conditions n) (c : Choice n) :
    pins k t x H c = pins k t x' H c := by
  have eq : (Event.path k x).dir t = (Event.path k x').dir t := dir
  cases c with
  | idle => rfl
  | single i v f =>
    rw [pins,pins,directLanes,directLanes]
    congr 1
    funext y
    simp only [directPin,directSite,eq,site,dir]
  | pair i o => simp only [pins,doubleLanes,pairSite,Sibling,eq,site]

theorem recoverChoice (site : (Event.path k x).site t = (Event.path k x').site t)
    (dir : Event.turn x t = Event.turn x' t)
    (eq : atTime b t = atTime b' t) (m : matchesChoice k t x y b c)
    (hy : history (pins k t x H c) y') : matchesChoice k t x' y' b' c := by
  cases c with
  | idle => exact eq.symm.trans m
  | pair i o =>
    obtain ⟨p,h,left,right⟩ := m
    exact ⟨p,eq.symm.trans h,dir ▸ left,by rw [←dir]; exact right⟩
  | single i visit far =>
    obtain ⟨action,oldSite,oldBit,lift⟩ := m
    specialize hy i
    rw [pins,directLanes,replaceLane,if_pos rfl] at hy
    have bit : (Event.path k x).dir t = (Event.path k x').dir t := dir
    have same : (Event.path k (y i)).site t = (Event.path k (y' i)).site t :=
      oldSite.trans hy.1.2.symm
    have turn : (Event.path k (y i)).dir t = (Event.path k (y' i)).dir t :=
      oldBit.trans hy.2.symm
    rw [Path.follows,Path.follows,site,bit,same,turn,dir] at lift
    refine ⟨eq.symm.trans action,?_,?_,?_⟩
    · rw [hy.1.2,directSite,site,bit]
      rfl
    · exact hy.2.trans (by rw [dir])
    rw [Path.follows,Path.follows]
    exact lift

#print axioms recoverChoice
#print axioms pinsEq
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
