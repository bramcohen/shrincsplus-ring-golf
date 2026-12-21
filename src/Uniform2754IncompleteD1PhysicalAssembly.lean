import Uniform2754IncompleteD1LiveFrame
import Uniform2754IncompleteD1BranchCover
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

open Layout _root_.Uniform2754.D1.Fresh
open LateCount.Full.Alive LateCount.Full.Alive.Prefix LateCount.Full.Alive.Prefix.LoadFamily
variable {q : ℕ} {j : Fin 44} {k : Fin 3} {z : ℕ × ℕ}

def physicalTurns (k : Fin 3) (j : Fin 44) (q : ℕ) (z : ℕ × ℕ) :=
  ∀ t ≤ j.val, ∀ u : LateCount.Full.Alive.Prefix.Frame q j.val, ∀ h : LiveFrame k j z t u,
    ∀ a ∈ LateCount.Full.Alive.Prefix.branches h.view.activeSet h.view.waiting,
      childCover t (fun v => Nonempty (LiveFrame k j z (t+1) v))
        (caseDemand h.view (classBill k j q z) a) (caseBudget h.view rankPrice a)

def physicalFromTurns (p : physicalTurns k j q z) : PhysicalCover k j q z := by
  refine ⟨fun t u => Nonempty (LiveFrame k j z t u),fun o S => ⟨LiveFrame.first k j z o S⟩,
    fun _ _ h => h.some.support,fun _ _ h => h.some.reset,?_⟩
  intro t le u h
  obtain ⟨l,ok,hit,budget⟩ := turnCover h.some.view rankPrice (classBill k j q z)
    (by omega) (fun d v => Nonempty (LiveFrame k j z d v)) (p t le u h.some)
  exact ⟨l,ok,fun x y b pos hb => hit x y b ⟨pos,hb⟩,budget⟩

def physicalEnvelope (short : j.val ≤ 27) (charges : ℕ → ℚ)
    (physical : ∀ q ≤ 28, z ∈ classes q → physicalTurns k j q z)
    (checked : ∀ a ∈ 28::plan j k, z.1 ≤ a →
      anchorCost rankPrice ⟨Event.width k,a,j.val⟩ z ≤ charges a) :
    ClassEnvelope k j z charges :=
  envelope k j short z rankPrice charges
    (fun n le mem => (physicalFromTurns (physical n le mem)).proof) checked

#print axioms physicalEnvelope
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
