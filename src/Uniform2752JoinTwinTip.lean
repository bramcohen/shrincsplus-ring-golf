import Uniform2752JoinTipInsert
import Uniform2752JoinTwinScan

/-! Insertion at a tip without a logical uniqueness premise. Old labels
and links remain readable even if the scan sets a high twin marker. -/

namespace Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinClean (Value node node_inj)
open LowerFrames (seekPC)
open TopHash (slot start)
open HT3.Matched (Table old)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {s u t : MachineState} {l : Layer} {a : BitVec 256}

structure AnyAdded (s t : MachineState) (l : Layer) (n : Nat) : Prop where
  pc : t.pc = OwnerMatched.destination (seekPC l) (matched l) (s.getReg .x7)
  regs : RegsPreserved [.x8,.x9,.x16,.x19,.x26] s t
  marked : s.getReg .x26 ≠ 0 → t.getReg .x26 ≠ 0
  startEq : start t = start s
  endEq : (TopHash.slot t).toNat = (TopHash.slot s).toNat + 32
  link : extractWord32 (t.getMem (TopHash.slot s+16)) 0 = (s.getReg .x17).truncate 32
  label : extractWord32 (t.getMem (TopHash.slot s+24)) 0 = 0
  low : ∀ z : Word, z.toNat < (TopHash.slot s).toNat →
    extractWord32 (t.getMem z) 0 = extractWord32 (s.getMem z) 0
  keep : ∀ z : Word, z ≠ s.getReg .x4 →
    z.toNat < (start s).toNat ∨ (TopHash.slot s).toNat+32 ≤ z.toNat →
    t.getMem z = s.getMem z
  count : (start t).toNat + 32*(n+1) = (TopHash.slot t).toNat

theorem insert_any {n : Nat} (data : Parsed l s a) (h : Table s n 1) :
    ∃ t k, Steps image s k (k+15) t ∧ k ≤ 7*n+26 ∧ AnyAdded s t l n := by
  obtain ⟨u,go,pc,w⟩ := store data h
  obtain ⟨t,k,path,limit,out⟩ := OwnerMatched.scan (site l) pc w.layout
  have regs : RegsPreserved [.x8,.x9,.x16,.x19,.x26] s t := by
    intro j hj
    exact (out.regs j (by simp only [List.mem_cons,List.not_mem_nil] at hj ⊢; tauto)).trans
      (w.regs _ (by simp only [List.mem_cons,List.not_mem_nil] at hj ⊢; tauto))
  have frame : u.getReg .x4 = s.getReg .x4 := w.regs _ (by decide)
  have mode : u.getReg .x7 = s.getReg .x7 := w.regs _ (by decide)
  have below := h.space.nodeBefore
  have startEq : start t = start s := by
    have e := out.start
    rw [frame,w.keep _ (.inl (by omega))] at e
    rw [start,regs .x4 (by decide),e]; rfl
  have endEq : (TopHash.slot t).toNat = (TopHash.slot s).toNat + 32 := by
    have e := out.newEnd
    rw [frame,w.dst] at e
    rw [TopHash.slot,regs .x4 (by decide),BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (by decide),e]
  refine ⟨t,18+(k+TopTwins.charge (u.getReg .x7)),?_,?_,
    ?_,regs,?_,startEq,endEq,?_,?_,?_,?_,?_⟩
  · rw [show 18+(k+TopTwins.charge (u.getReg .x7))+15 =
      33+(k+TopTwins.charge (u.getReg .x7)) by omega]
    exact go.trans path
  · unfold TopTwins.charge
    split_ifs <;> omega
  · rw [out.pc,mode]
  · intro bad
    exact out.marked (by rw [w.regs .x26 (by decide)];exact bad)
  · rw [out.low,w.links,halves,
      (WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]
  · rw [out.low,w.flags,halves,
      (WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]
    rfl
  · intro z lo
    rw [out.low,w.keep _ (.inl lo)]
  · intro z ne gap
    have count := h.count
    exact (out.outside w.layout z (by rwa [frame]) (by rwa [w.cur,w.dst])).trans
      (w.keep _ (by omega))
  · rw [startEq,endEq]
    have := h.count
    omega

#print axioms insert_any
end Alias29.U2752.Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip
