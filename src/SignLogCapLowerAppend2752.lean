import SignLogCapLowerTag2752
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

variable {l : Layer} {s t : MachineState} {j k n m : ℕ} {d : Word}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {xs : List Word}

open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC)

theorem Resident.append_finish (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (ne : j ≠ k) (i : Fin 128) (pc : s.pc = appendPC l)
    (valid : accessValid (s.getReg .x4 + 20) 4 = true)
    (limit : accessValid (s.getReg .x4 + 8) 4 = true)
    (near : parent s = s.getReg .x6) (slot : bucket s = head l j i)
    (lt : n < capacity l j) (atNext : s.getReg .x8 = record l j n)
    (zero : pointer s (s.getReg .x8+28) = 0)
    (mode : s.getReg .x7 = 0) (frame : TopTwins.Frame s) (low : (s.getReg .x4).toNat < 0xc0000) :
    ∃ u t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 2571 ∧
      Outcome (LogHeads.Append.loaded (appending l s)) u (ends i) (ps i) 256 ∧
      Resident l k m t qs rest ∧
      ((t = u ∧ t.pc = missPC l ∧ t.mem = s.mem) ∨
       (t.pc = TopSeek.loc (seekPC l) 18 ∧
        u.mem = (s.setWord32 (ends i) ((s.getReg .x8).truncate 32)).mem ∧
        OwnerMatched.Written (seekPC l) (matched l) u t ∧
        Resident l j (n+1) t (fun r => if r = i then ps i ++ [s.getReg .x8] else ps r)
          (fun r => if r = i then s.getReg .x8 + 28 else ends r))) := by
  obtain ⟨u,c,run,bound,out,other,miss | saved⟩ :=
    a.appendCall b ne i pc valid limit near slot lt atNext zero
  · exact ⟨u,u,c,run,by omega,out,other,.inl ⟨rfl,miss⟩⟩
  obtain ⟨pos,write,next⟩ := saved
  have node : u.getReg .x4 = s.getReg .x4 := out.regs .x4 (by decide)
  have kept : TopTwins.Frame u := by
    constructor <;> rw [node]
    exacts [frame.aligned,frame.room]
  have lazyMode : u.getReg .x7 = 0 := (out.regs .x7 (by decide)).trans mode
  obtain ⟨t,last,back,done,ours,theirs⟩ :=
    tag_finish pos lazyMode kept (by rw [node]; exact low) next other
  exact ⟨u,t,_,run.trans last,by omega,out,theirs,.inr ⟨back,write,done,ours⟩⟩

#print axioms Resident.append_finish
end Alias29.U2752.LogHeap.Meter
