import SignLogCapLowerPosted2752
import SignLogCapLowerProtect2752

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
open OwnerMatched.Meter (Effect)
open TopHash (start slot)
variable {l : Layer} {s t u : MachineState} {j n : Nat}

def Untouched (x : Word) := OffArena x ∧
  (x.toNat < 0x2000 ∨ 0x2060 ≤ x.toNat ∨ x = 0x2008)

structure Returned (l : Layer) (s t : MachineState) : Prop where
  pc : t.pc = TopSeek.loc (seekPC l) 18
  regs : RegsPreserved (.x1 :: .x26 :: TopHash.clobber) s t
  flag : t.getReg .x26 = s.getReg .x26 ∨ t.getReg .x26 = 1
  startEq : TopHash.start t = TopHash.start s
  finish : (slot t).toNat = (slot s).toNat + 32
  mem : ∀ x, Untouched x → x ≠ s.getReg .x4 → t.getMem x = s.getMem x

theorem returned_deep (e : Effect l s t) (hi : j < count l)
    (st : TopHash.start s = lists l j) (fin : slot s = record l j n) (lt : n < capacity l j) :
    Returned l s t := by
  refine ⟨e.pc,e.regs,e.flag,e.startEq,e.finish,?_⟩
  rintro x ⟨off,hx⟩ ne
  rcases hx with low|high|rfl
  · apply e.mem x (.inl low) ne
    rw [st]; have := (list_span hi.le).1; omega
  · apply e.mem x (.inr high) ne
    rw [st,fin]
    have := (list_span hi.le).1
    have := (room_live hi lt (latest l j n)).bounds hi
    unfold OffArena at off
    omega
  · exact e.tree

theorem untouched_pending (space : TopHash.Space s) (hi : j < count l)
    (fin : slot s = record l j n) (lt : n < capacity l j)
    (x : Word) (off : OffArena x) : (pending l s).getMem x = s.getMem x := by
  apply OwnerMatched.Meter.away l space
  rw [fin]
  have := (room_live hi lt (latest l j n)).bounds hi
  unfold OffArena at off
  omega

theorem returned_index (space : TopHash.Space s) (hi : j < count l)
    (fin : slot s = record l j n) (lt : n < capacity l j)
    (f : TopHash.Frame s t) (post : Posted (pending l t) u)
    (pc : u.pc = TopSeek.loc (seekPC l) 18) : Returned l s u := by
  obtain ⟨room,dst,_⟩ := space.move f
  have reg := f.regs .x4 (by decide)
  have ptr : (pending l t).getReg .x4 = s.getReg .x4 := reg
  have keep := untouched_pending (l := l) room hi (dst.trans fin) lt
  have regs : RegsPreserved (.x1 :: TopHash.clobber) s u := by
    intro z hz
    have pre : (pending l t).getReg z = t.getReg z := by
      cases z <;> first | exact absurd (by decide) hz | rfl
    have mid := post.regs z (by
      simp only [TopHash.clobber,LogHeads.Append.clobber,List.mem_cons,List.not_mem_nil] at hz ⊢
      tauto)
    exact mid.trans (pre.trans (f.regs z (by simp only [List.mem_cons] at hz; tauto)))
  refine ⟨pc,fun z hz => regs z (by simp only [List.mem_cons] at hz ⊢; tauto),
    .inl (regs _ (by decide)),?_,?_,?_⟩
  · rw [post.start,TopHash.start,TopHash.start,ptr,← reg,OwnerMatched.Meter.away l room _
      (.inl (by have := room.nodeBefore; omega)),reg,f.mem _ (.inr space.nodeFrame.lo)]
  · rw [post.finish,show (pending l t).getReg .x8 = slot t from rfl,dst]
  · rintro x ⟨off,hx⟩ ne
    rw [post.mem _ off (by rw [ptr]; exact ne),keep x off]
    rcases hx with low|high|rfl
    · exact f.mem _ (.inl low)
    · exact f.mem _ (.inr high)
    · exact f.tree

#print axioms returned_deep
#print axioms returned_index
end Alias29.U2752.LogHeap.Meter
