import SignLogCapLowerPair2752
import SignLogCapLowerScan2752
import SignLogHeadCalls2752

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

theorem Resident.appendCall (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (ne : j ≠ k) (i : Fin 128) (pc : s.pc = appendPC l)
    (valid : accessValid (s.getReg .x4 + 20) 4 = true)
    (limit : accessValid (s.getReg .x4 + 8) 4 = true)
    (near : parent s = s.getReg .x6) (slot : bucket s = head l j i)
    (lt : n < capacity l j) (atNext : s.getReg .x8 = record l j n)
    (zero : pointer s (s.getReg .x8+28) = 0) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 2568 ∧
      Outcome (LogHeads.Append.loaded (appending l s)) t (ends i) (ps i) 256 ∧ Resident l k m t qs rest ∧
      ((t.pc = missPC l ∧ t.mem = s.mem) ∨
       (t.pc = tagPC l ∧
        t.mem = (s.setWord32 (ends i) ((s.getReg .x8).truncate 32)).mem ∧
        Resident l j (n+1) t (fun r => if r = i then ps i ++ [s.getReg .x8] else ps r)
          (fun r => if r = i then s.getReg .x8 + 28 else ends r))) := by
  have x := a.mem (t := appending l s) rfl
  have y := b.mem (t := appending l s) rfl
  obtain ⟨t,c,run,price,out,keep,last⟩ :=
    x.pair y ne i rfl valid limit near slot lt atNext zero
  refine ⟨t,_,(append_call pc).trans run,by omega,out,keep,?_⟩
  rcases last with ⟨fail,mem⟩|⟨back,write,next⟩
  · exact .inl ⟨fail.trans (by
      change ((appendPC l + 4 + 624) &&& ~~~1#64) = missPC l
      cases l <;> decide),mem⟩
  exact .inr ⟨back.trans (by
    change ((appendPC l + 4 + 44) &&& ~~~1#64) = tagPC l
    cases l <;> decide),write,next⟩

theorem Resident.scanCall (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (pc : s.pc = scanPC l) (valid : accessValid (s.getReg .x20 + 24) 4 = true)
    (base : s.getReg .x6 = 0x92040)
    (limit : saved s = 0 → accessValid (s.getReg .x8 + 8) 4 = true) (root : s.getReg .x4 = 0x92040)
    (rem : Suffix s (live l j n) xs d) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 14 ∧ LogHeads.Scan.Result (scanning l s) t ∧
      Resident l j n t ps ends ∧ Resident l k m t qs rest ∧
      ((xs = [] ∧ t.pc = advancePC l ∧ t.mem = s.mem) ∨
       (∃ x ys, xs = x::ys ∧ live l j n x ∧
         t.pc = pairPC l ∧ t.getReg .x16 = x+32 ∧
         t.mem = (s.setWord32 (cur s) ((x+28).truncate 32)).mem ∧
         saved t = x+28 ∧ Held t (live l j n) ys d)) := by
  have x := a.mem (t := scanning l s) rfl
  have y := b.mem (t := scanning l s) rfl
  have validCur : accessValid (cur s) 4 = true := by rw [cur,root]; decide
  have ready : LogHeads.Scan.Ready (scanning l s) :=
    ⟨rfl,valid,root.trans base.symm,validCur,limit⟩
  have suf : Suffix (scanning l s) (live l j n) xs d := ⟨rem.chain.keep rfl,rem.used⟩
  obtain ⟨t,c,run,price,out,left,right,last⟩ := x.scan y ready root suf
  refine ⟨t,_,(scan_call pc).trans run,by omega,out,left,right,?_⟩
  rcases last with ⟨empty,adv,mem⟩|⟨p,ys,eq,hp,back,reg,write,link,rest⟩
  · exact .inl ⟨empty,adv.trans (by
      change ((scanPC l + 4 + 48) &&& ~~~1#64) = advancePC l
      cases l <;> decide),mem⟩
  exact .inr ⟨p,ys,eq,hp,back.trans (by
    change ((scanPC l + 4 + 20) &&& ~~~1#64) = pairPC l
    cases l <;> decide),reg,write,link,rest⟩

#print axioms Resident.appendCall
#print axioms Resident.scanCall
end Alias29.U2752.LogHeap.Meter
