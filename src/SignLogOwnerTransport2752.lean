import SignLogOwnerChecks2752
import SignLogPackShift2752

/-! No earlier rejection on a path to the status test. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {s t : MachineState} {n c : ℕ}

theorem not_reject (run : Steps Signer.image s n c t)
    (done : t.pc = 0x74ac) (h : Hash) : s.pc ≠ 0x136c := by
  intro pc
  have e := Signer.Scan.failure pc h (n+2)
  rw [show n+2+3 = 5+n by omega,run.execute,evalWithAnswerFn_map] at e
  by_cases no : t.getReg .x10 = 0
  · rw [Signer.PackTail.zero done no h 0] at e
    have cost := congrArg Execution.cycles e
    change c + 5 = 3 at cost
    omega
  · rw [Signer.PackTail.nonzero done no h 1] at e
    have bad := congrArg Execution.exit e
    change Exit.success = .failure at bad
    contradiction

theorem transport {im : Image} (shared : Windows im) (pack : CodeAt im 0x621c Pack.strip)
    (run : Steps Signer.image s n c t) (h : Hash)
    (start : Next s) (done : t.pc = 0x74ac) :
    Prefix im h ownerStop s t n := by
  induction run with
  | refl => exact Prefix.refl
  | @step s u t i k d op step tail ih =>
    rcases start with here | safe | reject
    · obtain ⟨op',next⟩ := lift_one shared here op step
      have go : ¬ ownerStop s := by
        rcases here with main | ⟨aux,_⟩
        · rintro (a|a) <;> rw [a] at main <;> exact absurd main (by decide)
        · rintro (a|a) <;> rw [a] at aux <;> exact absurd aux (by decide)
      have one : Prefix im h ownerStop s u 1 := Prefix.ordinary go op' step
      rw [Nat.add_comm k 1]
      exact one.trans (ih next done)
    · exact Pack.transport_on pack (.step op step tail) h (Or.inl safe) done
    · exact absurd reject (not_reject (.step op step tail) done h)

#print axioms not_reject
#print axioms transport
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Opening
