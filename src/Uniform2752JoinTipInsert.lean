import Uniform2752JoinTipStore
import Uniform2752JoinExtend

/-! A nonzero tip nonce can have older records. On a clean logical
extension the machine compares all of them, preserves every old word
and writes a clear TWIN for the new slot. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value node node_inj)
open LowerFrames (seekPC)
open TopHash (slot start)
open HT3.Matched (Table old)
open JoinExtend (Records)
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {s u t : MachineState} {l : Layer} {a : BitVec 256}
  {read : Body → Value} {A : List Body} {x : Body}

theorem no_hit (h : Table s A.length 1) (w : Written s u A.length)
    (prior : JoinExtend.Records s read A) (answer : node (read x) = (s.getReg .x13,s.getReg .x15))
    (unique : ((A ++ [x]).map read).Nodup) :
    TopTwins.Miss u A.length := by
  intro i hi hit
  have pos : TopTwins.slot u i = old s i := by rw [TopTwins.slot,w.cur]; rfl
  have addr := h.old hi
  have count := h.count
  have upper := h.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have next : (old s i + 8).toNat = (old s i).toNat + 8 := by
    rw [BitVec.toNat_add_of_lt (by change (old s i).toNat + 8 < 2^64; omega)]; rfl
  rw [TopTwins.Twin,pos,w.keep _ (.inl (by omega)),w.keep _ (.inl (by omega)),
    w.regs .x13 (by decide),w.regs .x15 (by decide)] at hit
  apply Uniform2752.JoinWords.fresh unique i hi
  apply node_inj
  have e := (prior i hi).1
  unfold JoinWrite.At at e
  rw [e,answer,hit.1,hit.2]

structure Added (s t : MachineState) (l : Layer) (n : Nat) : Prop where
  pc : t.pc = OwnerMatched.destination (seekPC l) (matched l) (s.getReg .x7)
  regs : RegsPreserved [.x8,.x9,.x16,.x19] s t
  startEq : start t = start s
  endEq : (TopHash.slot t).toNat = (TopHash.slot s).toNat + 32
  link : extractWord32 (t.getMem (TopHash.slot s+16)) 0 = (s.getReg .x17).truncate 32
  label : extractWord32 (t.getMem (TopHash.slot s+24)) 0 = 0
  keep : JoinExtend.Kept s t
  tree : t.getMem 0x2008 = s.getMem 0x2008
  count : (start t).toNat + 32*(n+1) = (TopHash.slot t).toNat

theorem insert (data : Parsed l s a) (h : Table s A.length 1)
    (prior : JoinExtend.Records s read A) (answer : node (read x) = (s.getReg .x13,s.getReg .x15))
    (unique : ((A ++ [x]).map read).Nodup) :
    ∃ t k, Steps image s k (k+15) t ∧ k ≤ 7*A.length+26 ∧
      Added s t l A.length ∧ JoinExtend.Records t read (A ++ [x]) := by
  obtain ⟨u,go,pc,w⟩ := store data h
  obtain ⟨t,k,path,limit,out⟩ := OwnerMatched.scan (site l) pc w.layout
  obtain ⟨v,result,flag,after⟩ := out.scan
  rcases result with ⟨_,same,unchanged⟩ | ⟨i,hi,_,hit,_⟩
  case inr => exact False.elim (no_hit h w prior answer unique i hi hit)
  have regs : RegsPreserved [.x8,.x9,.x16,.x19] s t := by
    intro j hj
    by_cases e : j = .x26
    · subst j
      exact flag.trans (same.trans (w.regs _ hj))
    exact (out.regs j (by simp only [List.mem_cons,List.not_mem_nil] at hj ⊢; tauto)).trans
      (w.regs _ hj)
  have frame : u.getReg .x4 = s.getReg .x4 := w.regs _ (by decide)
  have mode : u.getReg .x7 = s.getReg .x7 := w.regs _ (by decide)
  have outside (z : Word) (ne : z ≠ s.getReg .x4) : t.getMem z = u.getMem z :=
    (after z (by rwa [frame])).trans (unchanged z)
  have keep : JoinExtend.Kept s t := fun z _ ne gap => (outside z ne).trans (w.keep _ gap)
  have below := h.space.nodeBefore
  have upper := h.space.dest.hi
  have small : MEMORY_BYTES < 2^64 := by decide
  have apart (d : Word) (lo : d.toNat < 32) : TopHash.slot s + d ≠ s.getReg .x4 := by
    intro e
    rw [← e,BitVec.toNat_add_of_lt (by omega)] at below
    omega
  have startEq : start t = start s := by
    have e := out.start
    rw [frame,w.keep _ (.inl (by omega))] at e
    rw [start,regs .x4 (by decide),e]; rfl
  have endEq : (TopHash.slot t).toNat = (TopHash.slot s).toNat + 32 := by
    have e := out.newEnd
    rw [frame,w.dst] at e
    rw [TopHash.slot,regs .x4 (by decide),BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),e]
  have flags := (outside _ (apart 24 (by decide))).trans w.flags
  have value : JoinWrite.At t (TopHash.slot s) (read x) := by
    rw [JoinWrite.At,answer,outside _ (by simpa using apart 0 (by decide)),w.lo,
      outside _ (apart 8 (by decide)),w.hi]
  have clear : extractWord32 (t.getMem (TopHash.slot s+24)) 1 = 0 := by
    rw [flags,halves,(WordMem.extractWord32_replaceWord32_same _ _).2]
    rfl
  refine ⟨t,18+(k+TopTwins.charge (u.getReg .x7)),?_,?_,⟨?_,regs,startEq,endEq,?_,?_,keep,?_,?_⟩,
    JoinExtend.extend h keep startEq prior value clear⟩
  · rw [show 18+(k+TopTwins.charge (u.getReg .x7))+15 =
      33+(k+TopTwins.charge (u.getReg .x7)) by omega]
    exact go.trans path
  · unfold TopTwins.charge
    split_ifs <;> omega
  · rw [out.pc,mode]
  · rw [outside _ (apart 16 (by decide)),w.links,halves,
      (WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]
  · rw [flags,halves,(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]
    rfl
  · have low := h.space.nodeFrame.lo
    have addr : (0x2008 : Word).toNat < 0x2060 := by decide
    have ne : (0x2008 : Word) ≠ s.getReg .x4 := by intro e; rw [← e] at low; omega
    exact (outside _ ne).trans (w.keep _ (.inl (by omega)))
  · rw [startEq,endEq]
    have := h.count
    omega

#print axioms no_hit
#print axioms insert
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
