import HT3LaunchSecondInsert2752

/-! Statement and proofs; built by the lead before landing.

After the first parent insertion following the second pair, the stack and persistent registers are as before the pair. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.inserted_regs {m : Mode} {h : Hash} {s v t u : MachineState} {base : Word}
    {a : BitVec 256} (b : SecondPair m h s v t) (out : HT3.Matched.Inserted base t u a 0 1) :
    ∀ i ∈ Reg.x2 :: FirstEntry.persistent, u.getReg i = v.getReg i := by
  intro i hi
  refine Eq.trans ?_ (b.regs i hi)
  simp only [FirstEntry.persistent,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact out.regs _ (by decide)

#print axioms SecondPair.inserted_regs
end Alias29.U2752.HT3.Launch
