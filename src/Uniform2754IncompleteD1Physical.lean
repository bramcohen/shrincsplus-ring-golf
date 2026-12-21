import Uniform2754IncompleteD1StoredNext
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
variable {x x' : Ticket} {y y' : Fin q → Ticket} {b b' : Trace q j.val}

theorem LiveFrame.feeStep (le : t ≤ j.val) (p : h.requiresMove a c x y b) :
    FeeStep h a c x y b (h.newFees a c) (h.newPick c) := by
  obtain ⟨fund,act,wait,_⟩ := h.paid x y b p.1.1 p.1.2.1
  have legal := h.legalMove a c p
  obtain ⟨_,ne,sub⟩ := chosenLane legal p.2
  have away : ∀ i ∈ affected c, i ∉ busySet h.view := by
    intro i hi
    rw [busySet,(turnFacts h.view act wait p.1.2.2).2.2.2.1]
    exact legal.inactive (sub hi)
  exact ⟨oneUpdated _ _ _ fund.positive,
    LateCount.Full.Alive.Prefix.LoadFamily.balance _ _ _ _ fund.positive ne away,
    fun _ hi => updatedOff _ _ _ _ hi,fun _ _ _ => h.storedNext a c le p⟩

theorem constructChildren (k : Fin 3) (j : Fin 44) (short : j.val ≤ 27)
    (q : ℕ) (hq : q ≤ 28) (z : ℕ × ℕ) : actualChildren k j q z := by
  intro t le u h a c x y b p
  exact promote h a c hq le short p _
    (successorStep h a c le p (h.feeStep a c le p))

theorem coverTurns (k : Fin 3) (j : Fin 44) (short : j.val ≤ 27)
    (q : ℕ) (hq : q ≤ 28) (z : ℕ × ℕ) : physicalTurns k j q z :=
  (constructChildren k j short q hq z).leaves.turns

#print axioms constructChildren
#print axioms coverTurns
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
