import Uniform2754IncompleteD1PhysicalAssembly
import Uniform2754IncompleteD1LiveChoice
import Uniform2754IncompleteD1LeafCases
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
variable {q : ℕ} {j : Fin 44} {k : Fin 3} {z : ℕ × ℕ}

def physicalLeaves (k : Fin 3) (j : Fin 44) (q : ℕ) (z : ℕ × ℕ) :=
  ∀ t ≤ j.val, ∀ u : LateCount.Full.Alive.Prefix.Frame q j.val, ∀ h : LiveFrame k j z t u,
    ∀ a : TurnCase q, ∀ x y b, caseDemand h.view (classBill k j q z) a x y b →
      leaves h.view a rankPrice (classBill k j q z) h.dates
        (fun v => Nonempty (LiveFrame k j z (t+1) v))

theorem physicalLeaves.turns (p : physicalLeaves k j q z) : physicalTurns k j q z := by
  intro t le u h a _
  apply positiveCase _ _ _ _ h.nn
  intro x y b hit
  obtain ⟨fund,act,wait,dates⟩ := h.paid x y b hit.1 hit.2.1
  obtain ⟨_,kept,_,busyEq,_⟩ := turnFacts h.view act wait hit.2.2
  refine leavesCover _ _ _ _ h.dates _ h.nn ?_ ?_
    (fun _ _ _ => h.eligible a le) (p t le u h a x y b hit)
  · unfold busySet
    rw [busyEq,dates]
    exact fund.rank.counts.reset
  intro eq
  have law : validRoute (j:=j) k (x.1,fun i => (y i).1,b) := (rawPositive hit.1).1
  rw [h.view.size,act,kept,survivors_card,eq]
  exact law.last

#print axioms physicalLeaves.turns
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
