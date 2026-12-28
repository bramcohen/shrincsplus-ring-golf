import HT3LaunchSecondPair2752

/-! Statement and proofs; built by the lead before landing.

The four words of the third record are safe for the fourth seek. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem third_record_safe : ∀ p ∈ [(0x4bbe20 : Word), 0x4bbe28, 0x4bbe30, 0x4bbe38], fourthSafe p := by
  intro p hp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl <;> (unfold fourthSafe; decide)

#print axioms third_record_safe
end Alias29.U2752.HT3.Launch
