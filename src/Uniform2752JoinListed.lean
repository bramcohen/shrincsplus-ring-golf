import Uniform2752JoinCaller
import Uniform2752JoinAllocation

/-! Every address listed for the two root rows points to a full slot. -/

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
open LowerFrames (capacity)
noncomputable section
local instance listedEq : DecidableEq Body := Classical.typeDecidableEq _
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

variable {s : MachineState} {l : Layer} {j m : Nat} {c : Child}

theorem pointers_size (c : Child) : (pointers c).length = c.batch.length := by
  rw [pointers,JoinAction.addresses_eq,List.length_map]

private theorem index_saved {X : Type} [DecidableEq X] (A B : List X) (a : Nat) (x : X)
    (hx : x ∈ B) : ∃ i < (cells A B).length, a+32*(cells A B).idxOf x = a+32*i :=
  ⟨_,List.idxOf_lt_length_iff.mpr (mem_cells.mpr (List.mem_append_right _ hx)),rfl⟩

theorem listed (h : JoinSweep.Saved l j s m c) (hi : j < LowerFrames.count l) :
    Listed s (buffer l j) (pointers c) := by
  have low : 0xc0000 ≤ c.start := by rw [h.position];exact (LowerFrames.list_span hi.le).1
  have extent := JoinSweep.room hi
  have al := JoinSweep.buffer_align hi
  have size := h.size
  have aligned := h.result.aligned
  have room : c.start+32*(cells c.first c.batch).length ≤ buffer l j := h.result.room
  refine ⟨by omega,by omega,by rw [pointers_size];omega,h.result.produced.output.data,?_⟩
  intro y mem
  rw [pointers,JoinAction.addresses_eq] at mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  obtain ⟨i,lt,eq⟩ := index_saved c.first c.batch c.start x hx
  have addr : c.ref x = c.start+32*i := eq
  rw [addr]
  have pos : (w (c.start+32*i)).toNat = c.start+32*i := small (by omega)
  exact ⟨by omega,by omega,by omega⟩

#print axioms listed
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Batch
