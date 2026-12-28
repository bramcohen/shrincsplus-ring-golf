import Uniform2752JoinStable

/-! One local producer at seek. Every successful row increases the
allocated count or STEP, and no row can increase both. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinClean (Value)
open Uniform2752.JoinPackets (Body)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinState (Frame)
open JoinRecover (Child)
open JoinLoop (fieldNat Updated)
open JoinContinue (Stored)
open TopHash (slot start)
open TopSeek (loc startAt stateAddr)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 20000

def partner (l r : Child) (a : Nat) := if a%2 = 0 then r.start else l.start

structure Prefix (s : MachineState) (l r : Child) (m cap d k : Nat)
    (value : Body → Value) (out : List Pair) : Prop where
  cursor : Stored s (test l r m) l.first.length r.first.length cap (partner l r (fieldNat s 0)) out
  data : Linked s d k l r value (out.map (body l r))
  count : (slot s).toNat = d+32*out.length

variable {s t : MachineState} {d k m cap a cur blocks : Nat} {l r : Child} {value : Body → Value}
  {out : List Pair} {q : Hash} {b : Word}

theorem Prefix.bounds (h : Prefix s l r m cap d k value out) :
    out.length ≤ cap ∧ fieldNat s 0 ≤ l.first.length+r.first.length := by
  have st := h.cursor
  unfold Stored Frame at st
  split at st
  · exact ⟨st.fits,st.limit⟩
  · obtain ⟨_,_,_,_,inv⟩ := st
    exact ⟨inv.fits,Nat.le_of_succ_le inv.limit⟩

theorem Prefix.move (h : Prefix s l r m cap d k value out) (u : TopSeek.Kept s t)
    (eq : t.getReg .x4 = s.getReg .x4) : Prefix t l r m cap d k value out := by
  refine ⟨?_,?_,?_⟩
  · unfold Stored
    rw [kept_field u eq,kept_field u eq]
    exact h.cursor
  · refine ⟨?_,?_⟩
    · intro i hi
      have e := h.data.stored i hi
      exact ⟨by simpa only [JoinWrite.At,MachineState.getMem,u.mem] using e.value,
        by simpa only [MachineState.getMem,u.mem] using e.label,
        by simpa only [MachineState.getMem,u.mem] using e.flag⟩
    · intro i hi
      simpa only [MachineState.getMem,u.mem] using h.data.links i hi
  · have e : slot t = slot s := by simp only [slot,eq,MachineState.getMem,u.mem]
    rw [e,h.count]

theorem inserted_field (z : Nat) {i n : Nat} {ans : BitVec 256}
    (h : OwnerMatched.Inserted b i s t ans n k) (keep : JoinExtend.Kept s t)
    (lo : 0x2060 ≤ (s.getReg .x4).toNat) (before : (s.getReg .x4).toNat+64 ≤ (slot s).toNat) :
    fieldNat t z = fieldNat s z := by
  have pos : (stateAddr s).toNat = (s.getReg .x4).toNat+24 := by
    rw [stateAddr,BitVec.toNat_add]
    change ((s.getReg .x4).toNat+24)%2^64 = _
    have := (slot s).isLt
    omega
  have same : stateAddr t = stateAddr s := by rw [stateAddr,stateAddr,h.regs .x4 (by decide)]
  have mem := keep (stateAddr s) (.inr (by omega)) (by
    intro eq
    rw [eq] at pos
    omega) (.inl (by omega))
  rw [fieldNat,fieldNat,same,mem]

theorem row_progress (h : Prefix s l r m cap d k value out)
    (res : Exit q b s t l r m (fieldNat s 0) cap d k value out blocks)
    (lo : 0x2060 ≤ (s.getReg .x4).toNat)
    (span : TopSeek.Span (s.getReg .x4) 64) (lower : Beyond s d)
    (room : out.length < cap) (pos : (startAt s .x8).toNat = partner l r (fieldNat s 0)) :
    ∃ xs, Stable s t d cap ∧ Prefix t l r m cap d k value xs ∧
      xs.length = out.length+blocks ∧
      ((blocks = 0 ∧ t.pc = b ∧ fieldNat t 0 = fieldNat s 0 + 1 ∧ fieldNat t 1 = 0) ∨
       (blocks = 1 ∧ fieldNat t 0 = fieldNat s 0 ∧ fieldNat t 1 ≠ 0 ∧
         (s.getReg .x7 = 0 → t.pc = loc b 18) ∧ (s.getReg .x7 = 1 → t.pc = b))) := by
  rcases res with ⟨rfl,next,u,st,linked⟩ | ⟨v,i,rfl,_,u,ins,keep,same,st,linked,back,next⟩
  · obtain ⟨stable,endEq⟩ := of_update (d := d) (cap := cap) u lo span
    exact ⟨out,stable,⟨st _,linked,by rw [endEq,h.count]⟩,rfl,.inl ⟨rfl,next,u.step,u.cur⟩⟩
  · obtain ⟨stable,endEq⟩ := of_update (d := d) (cap := cap) u lo span
    have count : (slot v).toNat = d+32*out.length := by rw [endEq,h.count]
    have flag := same.trans (u.regs .x26 (by decide)).symm
    obtain ⟨more,newEnd⟩ := of_insert ins keep flag count room
    have saved (z : Nat) := inserted_field z ins keep (by rw [u.frame];exact lo)
      (by rw [u.frame,count];unfold Beyond at lower;omega)
    have step := saved 0
    have cur := saved 1
    rw [u.cur] at cur
    rw [u.step] at step
    refine ⟨_,stable.trans more,⟨?_,linked,?_⟩,?_,?_⟩
    · rw [step,← pos];exact st
    · rw [List.length_append,List.length_singleton,newEnd]
    · rw [List.length_append,List.length_singleton]
    · exact .inr ⟨rfl,step,by omega,back,next⟩

theorem progress (h : Prefix s l r m cap d k value out)
    (res : Exit q b s t l r m (fieldNat s 0) cap d k value out blocks)
    (mode : s.getReg .x7 = 1) (lo : 0x2060 ≤ (s.getReg .x4).toNat)
    (span : TopSeek.Span (s.getReg .x4) 64) (lower : Beyond s d)
    (room : out.length < cap) (pos : (startAt s .x8).toNat = partner l r (fieldNat s 0)) :
    ∃ xs, t.pc = b ∧ Stable s t d cap ∧ Prefix t l r m cap d k value xs ∧
      xs.length = out.length+blocks ∧
      fieldNat t 0 + xs.length = fieldNat s 0 + out.length + 1 := by
  obtain ⟨xs,stable,pre,len,exit⟩ := row_progress h res lo span lower room pos
  rcases exit with ⟨rfl,pc,step,_⟩ | ⟨rfl,step,_,_,pc⟩
  · exact ⟨xs,pc,stable,pre,len,by omega⟩
  · exact ⟨xs,pc mode,stable,pre,len,by omega⟩

#print axioms row_progress
#print axioms progress
end
end Alias29.U2752.JoinPick
