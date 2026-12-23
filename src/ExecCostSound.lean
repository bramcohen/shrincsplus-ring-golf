import Alias29Sim
import StepsVerificationPaths

/-! UNTESTED. A cost is sound when its steps do not exceed its cycles and each block is charged at
least `ORACLE_QUERY_RISCV_CYCLES` cycles. Soundness is closed under `ExecCost.add`, holds for zero,
for an ordinary `Steps` prefix `⟨k, cyc, 0, 0⟩` (by `Steps.le_cycles`) and for a hash query
`⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩` (blocks is `q.1 + 1`, so positive). -/

namespace ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64

def ExecCost.Sound (c : ExecCost) : Prop :=
  c.steps ≤ c.cycles ∧ ORACLE_QUERY_RISCV_CYCLES * c.blocks ≤ c.cycles

theorem ExecCost.sound_zero : ExecCost.zero.Sound := by
  refine ⟨Nat.le_refl _, ?_⟩
  show ORACLE_QUERY_RISCV_CYCLES * 0 ≤ 0
  rw [Nat.mul_zero]

theorem ExecCost.sound_add {a b : ExecCost} (ha : a.Sound) (hb : b.Sound) : (a.add b).Sound := by
  obtain ⟨ha1, ha2⟩ := ha
  obtain ⟨hb1, hb2⟩ := hb
  refine ⟨Nat.add_le_add ha1 hb1, ?_⟩
  show ORACLE_QUERY_RISCV_CYCLES * (a.blocks + b.blocks) ≤ a.cycles + b.cycles
  rw [Nat.mul_add]
  exact Nat.add_le_add ha2 hb2

theorem ExecCost.sound_steps {k cyc : Nat} (h : k ≤ cyc) :
    (⟨k, cyc, 0, 0⟩ : ExecCost).Sound := by
  refine ⟨h, ?_⟩
  show ORACLE_QUERY_RISCV_CYCLES * 0 ≤ cyc
  rw [Nat.mul_zero]
  exact Nat.zero_le _

theorem ExecCost.sound_hash (q : Query) :
    (⟨1, ORACLE_QUERY_RISCV_CYCLES * q.blocks, q.blocks, 1⟩ : ExecCost).Sound := by
  refine ⟨?_, Nat.le_refl _⟩
  show 1 ≤ ORACLE_QUERY_RISCV_CYCLES * q.blocks
  have h : ORACLE_QUERY_RISCV_CYCLES = 130 := rfl
  rw [h]
  unfold Query.blocks
  omega

theorem ExecCost.sound_of_steps {image : Image} {s t : MachineState} {k cyc : Nat}
    (h : ShrincsGolfCandidate.M167_2832.Machine.Rv.Steps image s k cyc t) :
    (⟨k, cyc, 0, 0⟩ : ExecCost).Sound :=
  ExecCost.sound_steps (ShrincsGolfCandidate.M167_2832.Machine.Rv.Steps.le_cycles h)

#print axioms ExecCost.sound_add
end ShrincsGolfCandidate.S2795.Machine.Base
