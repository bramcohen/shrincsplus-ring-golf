import SignLogPackTransport2752

/-! Reuse the reference pack strip in any image with the same code. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

variable {im : Image} {s t : MachineState} {n c : ℕ}

theorem shift_one (code : CodeAt im 0x621c strip) {i : Instruction}
    (safe : Safe s) (op : fetch Signer.image s = some i) (step : ordinaryStep s i = some t) :
    fetch im s = some i ∧ (Safe t ∨ t.pc = 0x74ac) := by
  obtain ⟨j,hj,pc,_⟩ := index_of_fetch (of_decide_eq_true safe.pc) op
  have len : j < strip.length := by rw [strip_length]; exact hj
  have word : strip[j]? = some strip[j] := List.getElem?_eq_getElem len
  have dec := (CodeAt.fetch_at strip_old j _ word s pc).symm.trans op
  exact ⟨(CodeAt.fetch_at code j _ word s pc).trans dec,(lift_one safe op step).2⟩

theorem transport_on (code : CodeAt im 0x621c strip) (run : Steps Signer.image s n c t) (h : Hash)
    (start : Safe s ∨ s.pc = 0x74ac) (done : t.pc = 0x74ac) :
    Prefix im h ownerStop s t n := by
  induction run with
  | refl => exact Prefix.refl
  | @step s u t i k d op step tail ih =>
    have safe : Safe s := by
      rcases start with ok | pc
      · exact ok
      have cost := no_return (.step op step tail) pc done h
      have := positive i
      omega
    obtain ⟨op',next⟩ := shift_one code safe op step
    have go : ¬ ownerStop s := by
      have range : 0x621c ≤ s.pc.toNat ∧ s.pc.toNat < 0x69cc := of_decide_eq_true safe.pc
      rintro (a|a) <;> rw [a] at range <;> exact absurd range (by decide)
    have one : Prefix im h ownerStop s u 1 := Prefix.ordinary go op' step
    rw [Nat.add_comm k 1]
    exact one.trans (ih next done)

#print axioms shift_one
#print axioms transport_on
end Alias29.U2752.SignerLog.Scan.TargetStages.Issue.Pack
