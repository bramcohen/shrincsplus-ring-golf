import SignLogCapLowerRange2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.TopSeek.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

variable {s t : MachineState} {l : Layer} {n : ℕ}

structure RowReady (s : MachineState) (n : ℕ) : Prop where
  mode : s.getReg .x7 = 0
  deep : s.getReg .x4 ≠ s.getReg .x6
  frame : Span (s.getReg .x4) 64
  peer : Span (s.getReg .x8) 64
  draw : Span (s.getReg .x9) 64
  source : Span (current s) 32
  space : Span (s.getReg .x16) (32*n)
  endAt : (limit s).toNat = (s.getReg .x16).toNat + 32*n

def RowEnd (l : Layer) (s t : MachineState) (n v : ℕ) : Prop :=
  (v = n ∧ t.pc = LowerFrames.seekPC l ∧ Changed s t (incWord s)) ∨
  ∃ i < n, v = i+1 ∧ t.pc = loc (LowerFrames.seekPC l) (matchAt l) ∧
    Changed s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s v).truncate 32)) ∧
    t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else current s) ∧
    t.getReg .x18 = (if s.getReg .x14 != 0 then current s else slot s i)

theorem row (pc : s.pc = loc (LowerFrames.seekPC l) 24) (a : RowReady s n) :
    ∃ t v, Steps SignerLog.image s (18+4*v) (18+4*v) t ∧ v ≤ n ∧ RowEnd l s t n v := by
  obtain ⟨u,front,here,r⟩ := prepare pc a.mode a.peer a.draw a.source a.deep
  have pos (i : ℕ) : slot u i = slot s i := by rw [slot,r.cursor]; rfl
  obtain ⟨t,c,run,_,last⟩ := partners (window l) (choose l) here
    (by rw [r.frame]; exact a.frame) n (by rw [r.cursor]; exact a.space)
    (by rw [r.stop,r.cursor]; exact a.endAt)
  have all := front.trans run
  rcases last with ⟨cost,_,dest,write⟩|⟨i,hi,cost,_,_,dest,write,x,y⟩
  · have out := r.change write
    rw [incWord,stateAddr,r.frame,r.step,MachineState.getMem,r.mem] at out
    rw [show 13+c = 18+4*n by omega] at all
    exact ⟨t,n,all,le_rfl,.inl ⟨rfl,dest,out⟩⟩
  · have out := r.change write
    have next : slot s i+32 = slot s (i+1) := by
      rw [slot,slot,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
      rfl
    rw [stateAddr,r.frame,MachineState.getMem,r.mem,pos,next] at out
    rw [r.side,pos,r.draw] at x y
    rw [show 13+c = 18+4*(i+1) by omega] at all
    exact ⟨t,i+1,all,hi,.inr ⟨i,hi,rfl,dest,out,x,y⟩⟩

#print axioms row
end Alias29.U2752.TopSeek.Deep
