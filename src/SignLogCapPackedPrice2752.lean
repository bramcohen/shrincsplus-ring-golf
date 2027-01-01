import SignLogCapFirstReturn2752
import SignLogCapTopStatus2752
import SignLogHT3LeafReturned2752

/-! See docs/reduction/LogCapTopPath2752.md. -/
namespace Alias29.U2752.LogCap.BootProof
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64
open Top (root scanFull)
open Top.Mem.SignerHeap (Front Status inputLeaves walk_status signer_seek)
open SignerLog (image matched_blocks top_call_code code_length)
open SignerLog.HT3Return (top_blocks top_call top_path)
open Signer.TopTokens (mark)
open Uniform2752.Digest (Mark)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

variable {sk : SecretKey} {m : Message} {h : Hash} {L t : MachineState}

theorem status_packed (front : Front (tailEntry sk m) L)
    (out : Status L t (evalWithAnswerFn h (Top.fullPass (inputLeaves h sk)))) :
    ∃ tag : Mark, PackedTopBack (tailEntry sk m) t tag t := by
  cases e : evalWithAnswerFn h (Top.fullPass (inputLeaves h sk)) with
  | none =>
    have zero := out.miss e
    exact ⟨fun _ => 0,⟨out.pc,fun nz => (nz zero).elim⟩,fun nz => (nz zero).elim⟩
  | some a =>
    have ok : evalWithAnswerFn h (root scanFull sk) = some (scanFull.pair a) := by
      rw [root,evalWithAnswerFn_bind,evalWithAnswerFn_map]
      change Option.map scanFull.pair
        (evalWithAnswerFn h (Top.fullPass (inputLeaves h sk))) = _
      rw [e]
      rfl
    obtain ⟨_,pair,chosen,kept⟩ := out.toExit.success front ok
    obtain ⟨back,span⟩ := top_of_front (sk := sk) (m := m) (p := scanFull.pair a)
      out.pc chosen kept
    exact ⟨mark (scanFull.pair a),packed_of_top_back back fun _ => ⟨pair,ok,span⟩⟩

/-- A price that only recognizes the PC suffices even on a failed top search. -/
theorem packed_of_price {post : MachineState → Prop}
    (price : FixedSegment image h post (Signer.Entry.treeState (tailEntry sk m))
      609051 7299987591)
    (ends : ∀ v, post v → v.pc = 0x1010) :
    ∃ tree tag, FixedSegment image h (PackedTopBack (tailEntry sk m) tree tag)
      (Signer.Entry.treeState (tailEntry sk m)) 609051 7299987591 := by
  obtain ⟨L,z,_,front,start,path,_,_⟩ := signer_seek sk m h
  have sim := walk_status (top_blocks matched_blocks) (top_call top_call_code) start
  obtain ⟨v,_,_,out,_,_,walk⟩ :=
    top_path h code_length sim (fun _ _ _ result _ => result.pc)
  obtain ⟨tag,back⟩ := status_packed (sk := sk) (m := m) (h := h) front out
  exact ⟨v,tag,(path.live.trans walk.live).until_return price ends back⟩

#print axioms status_packed
#print axioms packed_of_price
end Alias29.U2752.LogCap.BootProof
