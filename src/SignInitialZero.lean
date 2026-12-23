import InitialStateZero

/-! UNTESTED. The standard sign layout, secret key at 0 and message at 48, both 32 bytes: every
address from 80 up to `dataBase` is zero in the initial sign state. Uses the actual key and message
lengths, 32 each, so the rounded input ends are 32 and 80. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem initialState_sign_getMem_zero (submission : Submission)
    (input : Input submission.sizes .sign) (a : Word)
    (hk : submission.layout.secretKey = 0) (hm : submission.layout.message = 48)
    (ha1 : 80 ≤ a.toNat) (ha2 : a.toNat < Riscv.dataBase (submission.image .sign))
    (hdata : Riscv.dataBase (submission.image .sign) +
      (submission.image .sign).data.length + 8 < 2 ^ 64) :
    (initialState submission .sign input).getMem a = 0 := by
  obtain ⟨secretKey0, message0⟩ := input
  have hl : ∀ {n : Nat} (x : Bytes n), (bytes x).length = n := by
    intro n x; simp [bytes]
  refine initialState_getMem_zero submission .sign (secretKey0, message0) a ?_ ?_ ha2 hdata
  · intro p hp
    simp only [inputBuffers, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [hl, hk, hm] <;> omega
  · intro p hp
    simp only [inputBuffers, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp only [hl, hk, hm] <;> omega

#print axioms initialState_sign_getMem_zero
end ShrincsGolfCandidate.S2795.Machine.Base
