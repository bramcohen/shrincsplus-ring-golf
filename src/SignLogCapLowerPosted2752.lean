import SignLogCapLowerIndexed2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending scanning scanPC appendPC pairPC advancePC tagPC missPC scan_call append_call)
open LogHeads.Append (parent pointer bucket Outcome)
open LogHeads.Scan (Suffix Held saved cur)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC addr)
open OwnerMatched.Meter (pending pending_label pending_bucket)
open LowerFrames (count)
open WordMem
variable {l : Layer} {s t u : MachineState} {j : Nat} {d : Word} {xs : List Word}

def OffArena (x : Word) := x.toNat < 0xc0000 ∨ 0xfcf000 ≤ x.toNat

theorem Inside.keep (hi : j < count l) (inside : Inside l j d)
    (v : BitVec 32) (write : u.mem = (s.setWord32 d v).mem)
    (x : Word) (hx : OffArena x) : u.getMem x = s.getMem x := by
  have lo := (list_span hi.le).1.trans inside.lo
  have high := inside.hi.trans (list_span (l := l) (j := j+1) hi).2.1
  have ne : x ≠ alignToDword d := by
    intro eq
    unfold OffArena at hx
    rw [eq,alignToDword_toNat] at hx
    omega
  have e : u.getMem x = (s.setWord32 d v).getMem x := congrFun write _
  rw [e,WordMem.setWord32_eq]
  exact MachineState.getMem_setMem_ne ne

structure Posted (s t : MachineState) : Prop where
  regs : RegsPreserved (.x1 :: .x9 :: LogHeads.Append.clobber) s t
  start : TopHash.start t = TopHash.start s
  finish : (TopHash.slot t).toNat = (s.getReg .x8).toNat + 32
  mem : ∀ x : Word, OffArena x → x ≠ s.getReg .x4 → t.getMem x = s.getMem x

theorem posted (out : Outcome (LogHeads.Append.loaded (appending l s)) u d xs 256)
    (hi : j < count l) (inside : Inside l j d)
    (write : u.mem = (s.setWord32 d ((s.getReg .x8).truncate 32)).mem)
    (done : OwnerMatched.Written (seekPC l) (matched l) u t)
    (low : (s.getReg .x4).toNat < 0xc0000)
    (small : (s.getReg .x8).toNat + 32 ≤ 0xfcf000) : Posted s t := by
  have node : u.getReg .x4 = s.getReg .x4 := out.regs .x4 (by decide)
  have endReg : t.getReg .x4 = s.getReg .x4 := (done.regs .x4 (by decide)).trans node
  have dst : u.getReg .x8 = s.getReg .x8 := out.regs .x8 (by decide)
  have keep := inside.keep hi _ write
  have atEnd : t.getMem (s.getReg .x4) = replaceWord32 (s.getMem (s.getReg .x4)) 1
      ((s.getReg .x8 + 32).truncate 32) := by
    rw [done.mem,node,if_pos rfl,TopTwins.endWord,node,dst,keep _ (.inl low)]
  constructor
  · intro r hr
    have pre : (LogHeads.Append.loaded (appending l s)).getReg r = s.getReg r := by
      cases r <;> first | exact absurd (by decide) hr | rfl
    exact (done.regs r (by cases r <;> first | decide | exact absurd (by decide) hr)).trans
      ((out.regs r (by simp only [List.mem_cons] at hr; tauto)).trans pre)
  · rw [TopHash.start,TopHash.start,endReg,atEnd,(extractWord32_replaceWord32_other _ _).2]
  · rw [TopHash.slot,endReg,atEnd,(extractWord32_replaceWord32_same _ _).2,
      BitVec.zeroExtend,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth_of_le (by decide),
      BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by change (s.getReg .x8).toNat + 32 < 2^64; omega)]
    change ((s.getReg .x8).toNat + 32) % 2^32 = _
    omega
  · intro x hx ne
    rw [done.mem,node,if_neg ne,keep _ hx]

#print axioms Inside.keep
#print axioms posted
end Alias29.U2752.LogHeap.Meter
