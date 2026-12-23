import ShrincsGolf.Riscv

/-! UNTESTED. Every hash input has at least one block, so every hash call that `execute` charges
costs strictly positive cycles and compressions, for any registers `hashArgumentsValid` accepts. -/

namespace ShrincsGolf
open Riscv

theorem Query.blocks_pos (query : Query) : 0 < query.blocks := Nat.succ_pos _

theorem Riscv.hashInput_blocks_pos (state : RiscvZkvm.Rv64.MachineState) :
    0 < (hashInput state).blocks :=
  Query.blocks_pos _

theorem Riscv.hashCall_cycles_pos (state : RiscvZkvm.Rv64.MachineState) :
    0 < ORACLE_QUERY_RISCV_CYCLES * (hashInput state).blocks :=
  Nat.mul_pos (by decide) (Riscv.hashInput_blocks_pos state)

#print axioms Riscv.hashCall_cycles_pos
end ShrincsGolf
