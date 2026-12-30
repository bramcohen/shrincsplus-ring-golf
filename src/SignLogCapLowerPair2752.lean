import SignLogCapLowerResident2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LogHeads.Append (parent pointer bucket Outcome)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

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

#print axioms Resident.pair
end Alias29.U2752.LogHeap.Meter
