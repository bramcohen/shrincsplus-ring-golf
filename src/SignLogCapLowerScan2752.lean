import SignLogCapLowerResident2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Scan (Suffix Held Result Ready saved cur firstSlot)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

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

#print axioms Resident.begin
#print axioms Resident.cursor
#print axioms Resident.scan
end Alias29.U2752.LogHeap.Meter
