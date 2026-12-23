import InputWritesMemFrame

/-! UNTESTED. Generic zero memory of the initial state, any program and input: a word above the
rounded end of every input buffer and below `dataBase` is zero. Generalizes the candidate-specific
`zeroRange`; the bounds are explicit no-wrap hypotheses. -/

namespace ShrincsGolfCandidate.S2795.Machine.Base

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795
open ShrincsGolfCandidate.M167_2832.Machine.Rv

theorem initialState_getMem_zero (submission : Submission) (program : Program)
    (input : Input submission.sizes program) (a : Word)
    (hbuf : ∀ p ∈ inputBuffers submission.sizes submission.layout program input,
      p.1 + 8 * ((p.2.length + 7) / 8) ≤ a.toNat)
    (hlen : ∀ p ∈ inputBuffers submission.sizes submission.layout program input,
      p.1 + p.2.length + 8 < 2 ^ 64)
    (ha : a.toNat < Riscv.dataBase (submission.image program))
    (hdata : Riscv.dataBase (submission.image program) +
      (submission.image program).data.length + 8 < 2 ^ 64) :
    (initialState submission program input).getMem a = 0 := by
  unfold initialState
  simp only [MachineState.getMem_setReg]
  rw [getMem_foldl_writes _ _ a (fun p hp => Or.inr (hbuf p hp)) hlen]
  rw [getMem_writeBytesAsWords_ne]
  · rfl
  · intro k hk heq
    have h1 := congrArg BitVec.toNat heq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : Riscv.dataBase (submission.image program) < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : 8 * k < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega :
        Riscv.dataBase (submission.image program) + 8 * k < 2 ^ 64)] at h1
    omega

#print axioms initialState_getMem_zero
end ShrincsGolfCandidate.S2795.Machine.Base
