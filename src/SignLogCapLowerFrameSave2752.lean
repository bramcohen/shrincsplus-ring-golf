import SignLogCapLowerFrameMove2752
import SignLogCapLowerReadSite2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count cut addr)
open Uniform2752.JoinLabel (divisor)
set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 2300000

open LowerFrames (leaf_index)
open LowerFrames (base addr_nat count_le)
variable {l : Layer} {s t : MachineState} {a b : Account} {i j : Nat} {x : Word}

theorem Frames.returned (fs : Frames l a s) (r : Returned l s t)
    (ptr : s.getReg .x4 = addr i) (lo : 2 ≤ i) (hi : i < count l)
    (free : a.len i < capacity l i) : Frames l (a.bump i) t := by
  have root : (a.bump i).len 1 = 0 := by
    simp only [Account.bump,if_neg (by omega : 1 ≠ i),fs.root]
  refine ⟨?_,root⟩
  intro j small hj
  have f := fs.read j small hj
  have later : Later s t j := by
    intro x hx
    have fixed : FixedOffset x := .inr hx
    apply r.mem _ (fixed.safe hj)
    rw [ptr]
    intro eq
    have bad := (offset_eq hj hi fixed.bound (by decide : (0#64).toNat < 64)
      (eq.trans (BitVec.add_zero _).symm)).2
    rw [bad] at hx
    exact absurd hx (by decide)
  by_cases same : j = i
  · subst j
    obtain ⟨st,slot,_⟩ := f.current ptr
    have node := (r.regs .x4 (by decide)).trans ptr
    have first := r.startEq.trans st
    rw [TopHash.start,node] at first
    have pos : TopHash.slot t = record l i ((a.bump i).len i) := by
      have len : (a.bump i).len i = a.len i + 1 := by simp [Account.bump]
      apply BitVec.eq_of_toNat_eq
      rw [r.finish,slot,len,record_num hi free.le,record_num hi free]
      omega
    rw [TopHash.slot,node] at pos
    apply f.update later
    · rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 0) = 0#64 from rfl,BitVec.add_zero]
      exact first
    · rw [TopSeek.word,show alignToDword (BitVec.ofNat 64 4) = 0#64 from rfl,BitVec.add_zero]
      exact pos
  · have len : (a.bump i).len j = a.len j := by simp [Account.bump,same]
    rw [len]
    apply f.move later
    have safe := FixedOffset.safe (x := 0#64) (.inl rfl) hj
    rw [BitVec.add_zero] at safe
    apply r.mem _ safe
    rw [ptr]
    intro eq
    have h := congrArg BitVec.toNat eq
    rw [addr_nat (hj.trans_le (count_le l)).le,addr_nat (hi.trans_le (count_le l)).le,base,base] at h
    omega

#print axioms Frames.returned
end Alias29.U2752.LogHeap.Meter
