import Uniform2752JoinTripleAt

/-! Recover the tip scan invariant for a partial nonce list. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinProducer Uniform2752.JoinHeap Uniform2752.JoinReplay
open Uniform2752.JoinPackets (Body Producer)
open TopHash (triple Span)
open LowerFrames (base count_le)
open JoinSweep (Cursor)
open HT3.Matched (old)
open JoinExtend (Records)
open Uniform2752.JoinClean (Value)
open Uniform2752.JoinStore
open JoinNode (Node)
open JoinSweep (Saved Move buffer)
open LowerFrames (capacity)
open LowerFrames (seekPC)
open TopBatch (w read small)
open TopHash (start)
open RingRows (Run)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {s t : MachineState} {l : Layer} {j : Nat} {A : List Body} {value : Body → Value}

theorem records_iff {d : Nat} (pos : start t = w d) :
    JoinBand.Stored t d 1 value A ↔ JoinExtend.Records t value A ∧ Labels t A.length := by
  have addr (i : Nat) : old t i = w (d+32*i) := by
    rw [old,pos]
    exact bv_ofNat_add _ _
  constructor
  · intro stored
    constructor
    · intro i lt
      rw [addr]
      exact ⟨(stored i lt).value,(stored i lt).flag⟩
    · intro i lt
      rw [addr]
      apply BitVec.eq_of_toNat_eq
      rw [(stored i lt).label,Nat.mod_one]
      rfl
  · rintro ⟨data,labels⟩ i lt
    have cell := data i lt
    have label := labels i lt
    rw [addr] at cell label
    exact ⟨cell.1,by rw [label,Nat.mod_one];rfl,cell.2⟩

theorem restore (h : JoinBand.Stored s (JoinSweep.start l j) 1 value A)
    (cur : Cursor l s j t) (hi : j < LowerFrames.count l) (size : A.length ≤ capacity l j)
    (pos : start t = w (JoinSweep.start l j)) :
    JoinExtend.Records t value A ∧ Labels t A.length := by
  have lo : 0xc0000 ≤ JoinSweep.start l j := (LowerFrames.list_span hi.le).1
  have lim := JoinSweep.room hi
  have step := JoinSweep.end_eq hi
  unfold buffer at lim step
  have data : JoinBand.Band s t (JoinSweep.start l j) (JoinSweep.start l j+32*A.length) :=
    fun z left right valid => cur.slots z (by omega) (by omega) valid
  have stored := data.stored (by omega) (JoinSweep.start_align hi) le_rfl h
  exact (records_iff pos).mp stored

#print axioms records_iff
#print axioms restore
end
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
