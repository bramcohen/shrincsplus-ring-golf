import SignLogPackStrip2752
import SignLogPackPrefix2752
import SignPackExit

/-! A positive ordinary loop at the pack status test contradicts the
fixed exit charge. See SignLogPackControl2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {n c : ℕ}

private def status (s : MachineState) : Exit :=
  if s.getReg .x10 = 0 then .failure else .success

private def tariff (e : Exit) : ℕ := if e = .success then 4 else 5

private theorem effect (pc : s.pc = 0x74ac) (h : Hash) (fuel : ℕ) :
    let out := evalWithAnswerFn h (Riscv.execute Signer.image (fuel+5) s)
    out.exit = status s ∧ out.cycles = tariff (status s) := by
  intro out
  unfold out status
  by_cases zero : s.getReg .x10 = 0
  · rw [Signer.PackTail.zero pc zero h fuel,if_pos zero]
    exact ⟨rfl,rfl⟩
  · rw [show fuel+5 = fuel+1+4 by omega,Signer.PackTail.nonzero pc zero h (fuel+1),if_neg zero]
    exact ⟨rfl,rfl⟩

theorem no_return (run : Steps Signer.image s n c t)
    (start : s.pc = 0x74ac) (done : t.pc = 0x74ac) (h : Hash) : c = 0 := by
  have e := effect start h n
  have f := effect done h 0
  dsimp only at e f
  rw [Nat.add_comm n 5,run.execute,evalWithAnswerFn_map] at e
  change (evalWithAnswerFn h (Riscv.execute Signer.image 5 t)).exit = status s ∧
    c + (evalWithAnswerFn h (Riscv.execute Signer.image 5 t)).cycles = tariff (status s) at e
  rw [f.1,f.2] at e
  rw [e.1] at e
  omega

theorem positive (i : Instruction) : 0 < instructionCycles i := by
  unfold instructionCycles
  split <;> decide
theorem transport (run : Steps Signer.image s n c t) (h : Hash)
    (start : Safe s ∨ s.pc = 0x74ac) (done : t.pc = 0x74ac) :
    Prefix image h ownerStop s t n := by
  induction run with
  | refl => exact Prefix.refl
  | @step s u t i k d op step tail ih =>
    have safe : Safe s := by
      rcases start with ok | pc
      · exact ok
      have cost := no_return (.step op step tail) pc done h
      have := positive i
      omega
    obtain ⟨op',next⟩ := lift_one safe op step
    have go : ¬ ownerStop s := by
      have range : 0x621c ≤ s.pc.toNat ∧ s.pc.toNat < 0x69cc := of_decide_eq_true safe.pc
      rintro (a|a) <;> rw [a] at range <;> exact absurd range (by decide)
    have one : Prefix image h ownerStop s u 1 := Prefix.ordinary go op' step
    rw [Nat.add_comm k 1]
    exact one.trans (ih next done)

#print axioms effect
#print axioms no_return
#print axioms positive
#print axioms transport
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
