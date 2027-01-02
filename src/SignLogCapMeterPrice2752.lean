import SignLogCapFirstReturn2752
import SignLogCapTopStatus2752
import SignLogHT3LeafReturned2752
import SignLogCapMeterWalk2752
import SignLogCapMeterTransfer2752
import SignLogHT3SliceCode2752
import SignLogMatchedBlocks
import SignLogTopCallCode

namespace Alias29.U2752.LogCap.BootProof
set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

section
open ShrincsGolf OracleComp ShrincsGolf.Riscv RiscvZkvm.Rv64
open Top (root scanFull)
open Top.Mem.SignerHeap (Front Status inputLeaves walk_status signer_seek)
open SignerLog (image matched_blocks top_call_code code_length)
open SignerLog.HT3Return (top_blocks top_call top_path)
open Signer.TopTokens (mark)
open Uniform2752.Digest (Mark)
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
end

section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Top.Mem.SignerHeap (Start walk_metered walk_cycles)
open SignerLog (image matched_blocks top_call_code code_length)
open SignerLog.Scan.PathWindow (slice_fetch)
open SignerLog.HT3Return (window suffix suffix_at window_code segment_of_stopped)
theorem walk_price {L z : MachineState} {T : Top.Mem.Leaves}
    (h : Hash) (start : Start 0x5808 L T z) :
    FixedSegment image h (fun u => u.pc = 0x1010) z 176650 6660718945 := by
  have code : CodeAt image 0x5808 (suffix image 0x5808) :=
    suffix_at (by decide) (by decide) (by rw [code_length]; decide)
  let topWindow := window image 0x5808
  have call : TopCall.Code topWindow 0x5808 :=
    ⟨window_code (by decide) top_call_code.enter,window_code (by decide) top_call_code.exit⟩
  have site : HT3.Matched.Blocks topWindow 0x5808 := by
    refine ⟨window_code ?_ matched_blocks.hash,window_code ?_ matched_blocks.twins,
      window_code ?_ matched_blocks.scan,window_code ?_ matched_blocks.batch.batch,?_⟩
    · decide
    · decide
    · decide
    · decide
    · unfold TopCombine.Code
      exact window_code (by decide) matched_blocks.batch.combine
  have run := walk_metered site call start
  refine segment_of_stopped h (im := topWindow)
    (fun _ _ op => (slice_fetch code op).1) run ?_
  rintro t a c ⟨out,bill⟩ le
  refine ⟨out.pc,?_,bill.1,walk_cycles bill le⟩
  cases e : fetch topWindow t with
  | none => rfl
  | some i =>
    have lo := (slice_fetch code e).2.1
    rw [out.pc] at lo
    exact absurd lo (by decide)
end

section
open ShrincsGolf RiscvZkvm.Rv64
open Top.Mem.SignerHeap (signer_seek)
open SignerLog (image)
theorem tree_price (sk : SecretKey) (m : Message) (h : Hash) :
    FixedSegment image h (fun u => u.pc = 0x1010)
      (Signer.Entry.treeState (tailEntry sk m)) 557373 6749766421 := by
  obtain ⟨L,z,_,_,start,_,_,front⟩ := signer_seek sk m h
  have suffixRun := walk_price h start
  have run := front.bind (final := fun u => u.pc = 0x1010)
    (b' := 176650) (o' := 6660718945) (by
      intro u eq
      cases eq
      exact suffixRun)
  exact run

theorem common_price (sk : SecretKey) (m : Message) (h : Hash) :
    FixedSegment image h (fun u => u.pc = 0x1010)
      (Signer.Entry.treeState (tailEntry sk m)) 609051 7299987591 :=
  (tree_price sk m h).weaken (by decide) (by decide)

theorem packed_metered (sk : SecretKey) (m : Message) (h : Hash) :
    ∃ tree tag, FixedSegment image h (PackedTopBack (tailEntry sk m) tree tag)
      (Signer.Entry.treeState (tailEntry sk m)) 609051 7299987591 :=
  packed_of_price (sk := sk) (m := m) (common_price sk m h) (fun _ pc => pc)
end

end Alias29.U2752.LogCap.BootProof
