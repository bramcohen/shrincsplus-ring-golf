import Uniform2752ReaderPanel
import ReaderFieldsBuffer2752

/-! One panel for a family fixed before specialization. See R9aFields2752. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Outer.Joint.ExtMeterB.Seed
open _root_.Alias29.U2752.SignerLog (sub)
open _root_.Alias29.U2752.SignerLog.CapIssue.Writer (returned)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

structure CallArgs (K : Type) where
  es : History (enlarged sub.sizes)
  m : Message
  v : View (K × Coord)
  ticket : Lookup

namespace CallArgs
variable {K J : Type}

def call (u : CallArgs K) (p : Panel sub.sizes K) :=
  p.payload u.es u.m u.v u.ticket

variable (c : J → CallArgs K) (T : J → MachineState)

def install (base : Panel sub.sizes K) : Panel sub.sizes K :=
  { base with payload := fun es m v ticket =>
      if h : ∃ j, c j = ⟨es,m,v,ticket⟩ then returned (T h.choose) else none }

theorem installed (base : Panel sub.sizes K)
    (unique : ∀ j k, c j = c k → returned (T j) = returned (T k)) (k : J) :
    (c k).call (install c T base) = returned (T k) := by
  have h : ∃ j, c j = c k := ⟨k,rfl⟩
  change (if e : ∃ j, c j = c k then returned (T e.choose) else none) = _
  rw [dif_pos h]
  exact unique _ _ h.choose_spec

theorem unsupported (base : Panel sub.sizes K) (u : CallArgs K)
    (absent : ¬ ∃ j, c j = u) : u.call (install c T base) = none := by
  change (if e : ∃ j, c j = u then returned (T e.choose) else none) = _
  exact dif_neg absent

theorem exists_iff (base : Panel sub.sizes K) :
    (∃ p : Panel sub.sizes K, ∀ j, (c j).call p = returned (T j)) ↔
    ∀ j k, c j = c k → returned (T j) = returned (T k) := by
  constructor
  · rintro ⟨p,h⟩ j k eq
    rw [← h j,← h k,eq]
  · intro unique
    exact ⟨install c T base,installed c T base unique⟩

#print axioms installed
#print axioms unsupported
#print axioms exists_iff
end CallArgs
end
end Uniform2754.Compiler.Tape.ReaderService
