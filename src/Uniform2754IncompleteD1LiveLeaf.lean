import Uniform2754IncompleteD1LeafAssembly
import Uniform2754IncompleteD1LeafBound
import Uniform2754IncompleteD1SharedSite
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

open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
variable {q t : ℕ} {j : Fin 44} {k : Fin 3} {z : ℕ × ℕ}
variable {u : LateCount.Full.Alive.Prefix.Frame q j.val}
variable (h : LiveFrame k j z t u) (a : TurnCase q) (c : Choice q)
variable {x : Ticket} {y : Fin q → Ticket} {b : Trace q j.val}

def LiveFrame.requiresMove := LateCount.Full.Alive.Prefix.LoadFamily.requirement h.view a (classBill k j q z) c

theorem LiveFrame.legalMove (hit : h.requiresMove a c x y b) :
    LateCount.Full.Alive.Prefix.Legal k x y b := by
  have law : validRoute (j:=j) k (x.1,fun i => (y i).1,b) := (rawPositive hit.1.1).1
  exact ⟨law.single,law.double,law.idle,law.last⟩

theorem LiveFrame.dormant (hit : h.requiresMove a c x y b) :
    (∀ i, 1 ≤ h.funds.fee i) ∧
    ∀ i ∈ affected c, Dormant k x j.val
      (a.lanes h.view.waiting u.H h.view.activeSet t i) (h.dates i) (h.funds.fee i) ∧
      h.dates i ≤ t := by
  obtain ⟨fund,act,wait,dates⟩ := h.paid x y b hit.1.1 hit.1.2.1
  have legal := h.legalMove a c hit
  refine ⟨fund.positive,?_⟩
  intro i hi
  have off := legal.inactive ((chosenLane legal hit.2).2.2 hi)
  have eq := (turnFacts h.view act wait hit.1.2.2).2.2.2.1
  rw [offTurn a (by rw [eq]; exact off),dates]
  exact ⟨dormantDummy (j:=j) (fund.stored i off).1,fund.rank.counts.time i⟩

def LiveFrame.successor (x : Ticket) (b : Trace q j.val) :=
  paidChild h.view a rankPrice c (moveFor h.view a h.dates c) h.funds.fee x b

def actualChildren (k : Fin 3) (j : Fin 44) (q : ℕ) (z : ℕ × ℕ) :=
  ∀ t ≤ j.val, ∀ u : LateCount.Full.Alive.Prefix.Frame q j.val, ∀ h : LiveFrame k j z t u,
    ∀ a c x y b, h.requiresMove a c x y b →
      Nonempty (LiveFrame k j z (t+1) (h.successor a c x b))

theorem actualChildren.leaves (children : actualChildren k j q z) :
    physicalLeaves k j q z := by
  intro t le u h a _ _ _ _
  apply allLeaves
  intro c
  exact singleChild h.view a rankPrice _ _ c _ h.funds.fee h.dates h.nn j.isLt
    (fun _ _ hx hy => h.site hx hy t le_rfl)
    (fun _ _ _ => h.legalMove a c) (fun _ _ _ => h.dormant a c) (children t le u h a c)

#print axioms actualChildren.leaves
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
