import Uniform2752JoinListed
import Uniform2752JoinEdges

/-! Trace either a first-list pointer or a replay pointer into its
allocated slot. Both are valid operands of the lower path walk. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (w small read)
open JoinSweep (Cursor Suffix Plan)
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinStore (cells mem_cells)
open JoinRecover (Child)
open JoinSweep (Saved buffer)
open LowerFrames (count capacity)
noncomputable section
local instance trailEq : DecidableEq Body := Classical.typeDecidableEq _
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

def Slot (c : Child) (x : Word) :=
  ∃ i < (JoinAction.slots c).length, x = w (c.start+32*i)

variable {s : MachineState} {l : Layer} {j m : Nat} {c a b : Child} {x : Word}

private theorem at_ref {X : Type} [DecidableEq X] {A B : List X} {u : X}
    (mem : u ∈ A ++ B) (d : Nat) :
    ∃ i < (cells A B).length, d+32*(cells A B).idxOf u = d+32*i :=
  ⟨_,List.idxOf_lt_length_iff.mpr (mem_cells.mpr mem),rfl⟩

theorem Slot.of_ref {u : Body} (mem : u ∈ c.first ++ c.batch)
    (eq : x = w (c.ref u)) : Slot c x := by
  obtain ⟨i,hi,pos⟩ := at_ref mem c.start
  exact ⟨i,hi,eq.trans (congrArg w pos)⟩

theorem Slot.output {z : Nat} (mem : z ∈ pointers c) : Slot c (w z) := by
  rw [pointers,JoinAction.addresses_eq] at mem
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp mem
  exact Slot.of_ref (List.mem_append_right _ hu) rfl

theorem Slot.valid (slot : Slot c x) (h : JoinSweep.Saved l j s m c) (hi : j < LowerFrames.count l) :
    Lower.Cell x ∧ 0xc0000 ≤ x.toNat := by
  obtain ⟨i,lt,rfl⟩ := slot
  have low : 0xc0000 ≤ c.start := by rw [h.position];exact (LowerFrames.list_span hi.le).1
  have := JoinSweep.room hi
  have := h.result.aligned
  have := h.result.room
  have pos : (w (c.start+32*i)).toNat = c.start+32*i := small (by omega)
  exact ⟨⟨by omega,by omega,by omega⟩,by omega⟩

private theorem extend32 (y : BitVec 32) : y.zeroExtend 64 = w y.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),w,BitVec.toNat_ofNat]
  have := y.isLt
  omega

theorem Slot.children (slot : Slot c x)
    (links : JoinPick.Links s c.start a b (JoinAction.slots c)) :
    Slot a (Lower.children s x).1 ∧ Slot b (Lower.children s x).2 := by
  obtain ⟨i,lt,rfl⟩ := slot
  obtain ⟨u,hu,v,hv,_,left,right⟩ := links i lt
  have back (y : Word) : w y.toNat = y := by simp [w]
  dsimp only [Lower.children]
  refine ⟨Slot.of_ref hu ?_,Slot.of_ref hv ?_⟩
  · rw [← left,back];exact extend32 _
  · rw [← right,back];exact extend32 _

#print axioms Slot.children
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
