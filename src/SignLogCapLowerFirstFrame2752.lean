import SignLogCapLowerEffect2752
import SignLogCapLowerFirstLeaf2752
import SignLogCapLowerUp2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr seekPC)
open OwnerMatched.Meter (Effect)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {l : Layer} {s t u : MachineState}

structure LeftReturn (l : Layer) (u : MachineState) : Prop where
  pc : u.pc = TopSeek.loc (seekPC l) 18
  node : u.getReg .x4 = addr (cut l)
  par : TopSeek.field u 20 = addr (cut l/2)
  draw : TopSeek.first u (addr (cut l)) = lists l (cut l)
  peer : TopSeek.first u (addr (cut l+1)) = lists l (cut l+1)
  step : TopSeek.word u (addr (cut l/2)) 24 = 0
  ports : TopHash.Ports u
  root : u.getReg .x6 = 0x92040
  mode : u.getReg .x7 = 0
  ctrl : u.getReg .x3 = 0xb2000
  clear : u.getReg .x26 = 0

theorem left_return (first : First l s t) (e : Effect l t u) (clear : u.getReg .x26 = 0) :
    LeftReturn l u := by
  have hi : cut l < count l := by cases l <;> decide
  have peer : cut l+1 < count l := by cases l <;> decide
  have ptr := (e.regs .x4 (by decide)).trans first.frame
  have a := first.read (cut l) (by cases l <;> decide) hi
  have b := first.read (cut l/2) (by cases l <;> decide) (by omega)
  have c := first.read (cut l+1) (by omega) peer
  obtain ⟨_,par⟩ := initial_table first.frame a b
  have st : TopHash.start t = lists l (cut l) := by
    have rd := TopSeek.word_eq_getWord32 (frame_low hi).1.align t 0
    have bound := list_span hi.le
    have narrow : ((lists l (cut l)).truncate 32).zeroExtend 64 = lists l (cut l) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
      omega
    rw [TopHash.start,first.frame]
    have x := rd.trans ((congrArg (BitVec.zeroExtend 64) a.start).trans narrow)
    rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero] at x
    exact x
  have low : 0xc0000 ≤ (TopHash.start t).toNat := by rw [st]; exact (list_span hi.le).1
  have keep (x : Word) (hx : 0x2060 ≤ x.toNat ∧ x.toNat < 0xc0000 ∧ x ≠ addr (cut l)) :=
    e.mem x (.inr hx.1) (by rw [first.frame]; exact hx.2.2) (.inl (hx.2.1.trans_le low))
  refine ⟨e.pc,ptr,?_,?_,?_,?_,⟨(e.regs _ (by decide)).trans first.mode,
    (e.regs _ (by decide)).trans first.packet,(e.regs _ (by decide)).trans first.size,
    (e.regs _ (by decide)).trans first.output,(e.regs _ (by decide)).trans first.radix⟩,
    (e.regs _ (by decide)).trans first.root,(e.regs _ (by decide)).trans first.batch,
    (e.regs _ (by decide)).trans first.control,clear⟩
  · change TopHash.parent u = _
    rw [TopHash.parent,ptr,keep _ (by cases l <;> decide)]
    rw [TopHash.parent,first.frame] at par
    exact par
  · rw [← ptr]
    exact e.startEq.trans st
  · have rd := TopSeek.word_eq_getWord32 (frame_low peer).1.align t 0
    have bound := list_span peer.le
    have narrow : ((lists l (cut l+1)).truncate 32).zeroExtend 64 = lists l (cut l+1) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.truncate_eq_setWidth,BitVec.zeroExtend,BitVec.toNat_setWidth,BitVec.toNat_setWidth]
      omega
    rw [TopSeek.first,keep _ (by cases l <;> decide)]
    rw [← TopSeek.first,TopSeek.first_eq]
    exact rd.trans ((congrArg (BitVec.zeroExtend 64) c.start).trans narrow)
  · have rd := TopSeek.word_eq_getWord32
      (frame_low (show cut l/2 < count l by omega)).1.align t 24
    have old : TopSeek.word t (addr (cut l/2)) 24 = 0 :=
      rd.trans ((congrArg (BitVec.zeroExtend 64) b.step).trans rfl)
    rw [TopSeek.word,keep _ (by cases l <;> decide)]
    exact old

#print axioms left_return
end Alias29.U2752.LogHeap.Meter
