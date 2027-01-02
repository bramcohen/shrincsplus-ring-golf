import SignLogCapLowerResident2752
import SignLogHeadCalls2752

namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Scan (Suffix Held Result Ready saved cur firstSlot)
variable {l : Layer} {s t : MachineState} {j k n m : ℕ} {d : Word}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word} {xs : List Word}

theorem Resident.begin (a : Resident l j n s ps ends) (i : Fin 128)
    (zero : saved s = 0) (slot : firstSlot s = head l j i) :
    Suffix s (live l j n) (ps i) (ends i) ∧ (ps i).length ≤ n :=
  ⟨LogHeads.Scan.start a.bank i zero slot,a.len i⟩

theorem Resident.mem (a : Resident l j n s ps ends) (eq : t.mem = s.mem) :
    Resident l j n t ps ends :=
  ⟨a.row,a.size,⟨fun i => (a.bank.chain i).keep eq,a.bank.distinct,a.bank.used⟩,a.len⟩

theorem Resident.cursor (a : Resident l j n s ps ends) (ready : LogHeads.Scan.Ready s)
    (root : s.getReg .x4 = 0x92040) (v : BitVec 32)
    (eq : t.mem = (s.setWord32 (cur s) v).mem) : Resident l j n t ps ends := by
  refine a.write ready.cursor ?_ v eq
  intro q inside same
  have lo := (list_span a.valid.le).1.trans inside.lo
  rw [← same,cur,root] at lo
  exact absurd lo (by decide)

theorem Resident.scan (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (ready : LogHeads.Scan.Ready s) (root : s.getReg .x4 = 0x92040)
    (rem : Suffix s (live l j n) xs d) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 13 ∧ LogHeads.Scan.Result s t ∧
      Resident l j n t ps ends ∧ Resident l k m t qs rest ∧
      ((xs = [] ∧ t.pc = (s.getReg .x1 + 48) &&& ~~~1#64 ∧ t.mem = s.mem) ∨
       (∃ x ys, xs = x::ys ∧ live l j n x ∧
         t.pc = (s.getReg .x1 + 20) &&& ~~~1#64 ∧ t.getReg .x16 = x+32 ∧
         t.mem = (s.setWord32 (cur s) ((x+28).truncate 32)).mem ∧
         saved t = x+28 ∧ Held t (live l j n) ys d)) := by
  have room := fun x (hx : live l j n x) => room_live a.valid a.size hx
  have apart : ∀ x, live l j n x → cur s ≠ x+28 := by
    intro x hx eq
    have lo := (list_span a.valid.le).1.trans ((room x hx).inside a.valid).lo
    rw [← eq,cur,root] at lo
    exact absurd lo (by decide)
  obtain ⟨t,cost,run,limit,out,last⟩ := rem.step ready apart
    (fun x hx => ((room x hx).fits a.valid).2.1)
    (fun x hx => ((room x hx).fits a.valid).2.2)
  refine ⟨t,cost,run,limit,out,?_⟩
  rcases last with empty|hit
  · exact ⟨a.mem empty.2.2,b.mem empty.2.2,.inl empty⟩
  refine ⟨?_,?_,.inr hit⟩
  all_goals
    obtain ⟨x,ys,_,_,_,_,mem,_⟩ := hit
    first | exact a.cursor ready root _ mem | exact b.cursor ready root _ mem
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Append (parent pointer bucket Outcome)
variable {l : Layer} {s t : MachineState} {j k n m : ℕ}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word}

theorem Resident.pair (a : Resident l j n s ps ends) (b : Resident l k m s qs rest)
    (ne : j ≠ k) (i : Fin 128) (pc : s.pc = 0x3c54)
    (valid : accessValid (s.getReg .x4 + 20) 4 = true)
    (limit : accessValid (s.getReg .x4 + 8) 4 = true)
    (near : parent s = s.getReg .x6) (slot : bucket s = head l j i)
    (lt : n < capacity l j) (atNext : s.getReg .x8 = record l j n)
    (zero : pointer s (s.getReg .x8+28) = 0) :
    ∃ t cost, Steps SignerLog.image s cost cost t ∧ cost ≤ 2567 ∧
      Outcome (LogHeads.Append.loaded s) t (ends i) (ps i) 256 ∧ Resident l k m t qs rest ∧
      ((t.pc = (s.getReg .x1 + 624) &&& ~~~1#64 ∧ t.mem = s.mem) ∨
       (t.pc = (s.getReg .x1 + 44) &&& ~~~1#64 ∧
        t.mem = (s.setWord32 (ends i) ((s.getReg .x8).truncate 32)).mem ∧
        Resident l j (n+1) t (fun r => if r = i then ps i ++ [s.getReg .x8] else ps r)
          (fun r => if r = i then s.getReg .x8 + 28 else ends r))) := by
  have next : live l j (n+1) (s.getReg .x8) := atNext.symm ▸ latest l j n
  have r := room_live a.valid (show n+1 ≤ capacity l j from lt) next
  have unused : ¬live l j n (s.getReg .x8) := by rw [atNext]; exact fresh a.valid lt
  obtain ⟨t,cost,run,bound,out,done⟩ := a.bank.enter pc valid limit near slot
    (r.node a.valid) (r.fits a.valid).1 zero (r.apart a.valid a.row) unused
    (fun _ => grow) next
  refine ⟨t,cost,run,bound,out,?_⟩
  rcases done with fail|⟨back,store,insert⟩
  · refine ⟨⟨b.row,b.size,?_,b.len⟩,.inl fail⟩
    exact ⟨fun z => (b.bank.chain z).keep fail.2,b.bank.distinct,b.bank.used⟩
  have last := (a.bank.chain i).terminal
  have keep := b.write last.1 (fun _ y => (a.last i).ne y a.valid b.valid ne)
    ((s.getReg .x8).truncate 32) store
  refine ⟨keep,.inr ⟨back,store,a.row,lt,insert,?_⟩⟩
  intro z
  by_cases eq : z = i
  · rw [if_pos eq,List.length_append,List.length_singleton]
    exact Nat.add_le_add_right (a.len i) 1
  rw [if_neg eq]
  exact (a.len z).trans (Nat.le_succ n)
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads (appending scanning scanPC appendPC pairPC advancePC tagPC missPC scan_call append_call)
open LogHeads.Append (parent pointer bucket Outcome)
open LogHeads.Scan (Suffix Held saved cur)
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
end

end Alias29.U2752.LogHeap.Meter
