import Uniform2754IncompleteD1Funding
import Uniform2754IncompleteD1Carry
import Uniform2754IncompleteD1TraceFees
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1


open LateCount.Full.Alive LateCount.Full.Alive.Prefix
variable {q t : ℕ} {j : Fin 44} {k : Fin 3} {a : RouteCase q j}
variable {w w' : Funding q} {u v : LateCount.Full.Alive.Prefix.Frame q j.val}

abbrev sourceTicket (a : RouteCase q j) := dummy a.1
abbrev laneTickets (a : RouteCase q j) := fun i => dummy (a.2.1 i)

theorem Funded.advance (h : Funded k a w t u) (legal : validRoute k a) (le : t ≤ j.val)
    {l d : List (Fin q)}
    (track : Tracks (LateCount.Full.Alive.Prefix.active k (sourceTicket a) (laneTickets a)
      a.2.2 t) w.mask u.state.marks l d)
    (mask : w'.mask = advanceMask (rowFor k q j.val) t
      ((LateCount.Full.Alive.Prefix.calendar k (sourceTicket a) (laneTickets a) a.2.2).helpers t)
      w.mask)
    (hit : ∀ i, v.H i (laneTickets a i))
    (keep : ∀ b i, w.pick b = some i → w'.pick b = some i)
    (idle : ∀ i ∉ touched k (sourceTicket a) (laneTickets a) a.2.2 t,
      i ∉ busy k (sourceTicket a) (laneTickets a) a.2.2 (t+1) →
      v.H i = u.H i ∧ w'.fee i = w.fee i)
    (release : ∀ i ∈ touched k (sourceTicket a) (laneTickets a) a.2.2 t,
      i ∉ busy k (sourceTicket a) (laneTickets a) a.2.2 (t+1) →
      Stored k (sourceTicket a) j.val (v.H i) (t+1) (w'.fee i) (i ∈ recipients k a w'))
    (positive : ∀ i, 1 ≤ w'.fee i)
    (budget : w'.price * (∏ i, (w'.fee i : ℚ)) ≤ v.factor) :
    let r := rowFor k q j.val
    let s := u.state.reset r t
    let m := splitAt w.mask (LateCount.Full.Alive.Prefix.survivors k (sourceTicket a) (laneTickets a) a.2.2 t) l u.state.marks
    let move := physicalMove k (sourceTicket a) (laneTickets a) a.2.2 t
    v.state = LateCount.Full.Alive.Prefix.target r t s m move →
    w'.price = w.price * LateCount.Full.Alive.Prefix.multiplier rankPrice r t s m move →
    Funded k a w' (t+1) v := by
  intro r s m move state price
  refine ⟨?_,?_,hit,?_,positive,budget⟩
  · rw [state,mask,price]
    exact legal_advance h.rank legal j.isLt le
      (fun i hi => ⟨u.H i,w.fee i,(h.stored i hi).1,h.hit i⟩) track
  · rw [state]
    exact h.seen.step legal h.rank.center m
  · intro i free
    by_cases obs : i ∈ touched k (sourceTicket a) (laneTickets a) a.2.2 t
    · rw [observed_next,observedAt,if_pos obs]
      exact release i obs free
    obtain ⟨same,fee⟩ := idle i obs free
    rw [same,fee]
    exact carryStored (a:=w.pick) (b:=w'.pick) h.stored keep obs

#print axioms Funded.advance
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
