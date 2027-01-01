import SignLogPackPrefix2752
import SignLogIssue2752

/-! Terminal comparisons at the pack branch and early stops. See SignLogAgreement2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {s t u v : MachineState} {h : Hash} {i j b : ℕ}

theorem same_at_pc (pc : s.pc = t.pc) (mode : s.getReg .x5 = t.getReg .x5)
    (code : s.getReg .x10 = t.getReg .x10) : SameHalt s t := by
  refine ⟨?_,mode,code⟩
  unfold fetch
  rw [pc]

inductive PairEnd (u v : MachineState) : ℕ → Prop
  | accept (left : u.pc = 0x74ac) (right : v.pc = 0x74ac)
      (ok : u.getReg .x10 ≠ 0) (ok' : v.getReg .x10 ≠ 0) : PairEnd u v 3
  | refuse (left : u.pc = 0x74ac) (right : v.pc = 0x74ac)
      (no : u.getReg .x10 = 0) (no' : v.getReg .x10 = 0)
      (mode : u.getReg .x5 = v.getReg .x5) : PairEnd u v 2
  | stop (left : ownerStop u) (right : u.pc = v.pc)
      (mode : u.getReg .x5 = v.getReg .x5)
      (code : u.getReg .x10 = v.getReg .x10) : PairEnd u v 0

theorem PairEnd.paths {n : ℕ} (d : PairEnd u v n) (h : Hash) :
    ∃ x y, Prefix image h ownerStop u x n ∧ Prefix image h ownerStop v y n ∧
      Endpoint image ownerStop x ∧ Endpoint image ownerStop y ∧ SameHalt x y := by
  cases d with
  | accept a c ok ok' =>
    exact ⟨_,_,packed a ok,packed c ok',Or.inr ⟨packed_op _,rfl⟩,
      Or.inr ⟨packed_op _,rfl⟩,same_at_pc rfl rfl rfl⟩
  | refuse a c no no' mode =>
    exact ⟨_,_,rejected a no,rejected c no',Or.inl (Or.inr rfl),
      Or.inl (Or.inr rfl),same_at_pc rfl mode (no.trans no'.symm)⟩
  | stop a c mode code =>
    have right : ownerStop v := by unfold ownerStop; rw [← c]; exact a
    exact ⟨u,v,Prefix.refl,Prefix.refl,Or.inl a,Or.inl right,same_at_pc c mode code⟩

theorem owner_result (path : Prefix image h ownerStop s t i)
    (done : Endpoint image ownerStop t) (limit : i ≤ CYCLE_LIMIT) :
    (haltRun h s).1 = t ∧ (haltRun h s).2.steps = i := by
  have eq := path.finish done limit
  have state := congrArg Prod.fst eq
  have cost := congrArg Prod.snd eq
  exact ⟨state,cost⟩

theorem PairEnd.compare {n : ℕ} (d : PairEnd u v n)
    (left : Prefix image h ownerStop s u i) (right : Prefix image h ownerStop t v j)
    (small : i+n ≤ CYCLE_LIMIT) (small' : j+n ≤ CYCLE_LIMIT) :
    SameHalt (haltRun h s).1 (haltRun h t).1 ∧ (haltRun h s).2.steps = i+n := by
  obtain ⟨x,y,px,py,ex,ey,same⟩ := d.paths h
  obtain ⟨a,cost⟩ := owner_result (left.trans px) ex small
  have c := (owner_result (right.trans py) ey small').1
  rw [a,c]
  exact ⟨same,cost⟩

#print axioms same_at_pc
#print axioms PairEnd.paths
#print axioms owner_result
#print axioms PairEnd.compare
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue
