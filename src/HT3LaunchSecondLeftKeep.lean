import HT3LiveSecondReturnKeep
import HT3LaunchReturnSource2752

/-! Statement and proofs; built by the lead before landing.

The first parent insertion after the second pair keeps the words the left comparison reads. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open LeafMark (Mode)
set_option autoImplicit false

theorem SecondPair.left_keep {m : Mode} {h : Hash} {s v t u : MachineState} {a : BitVec 256}
    {base : Word} (b : SecondPair m h s v t) (tab : SecondTable t)
    (out : Matched.Inserted base t u a 0 1) :
    ∀ q ∈ (addr 128 + 24) :: addr 256 :: leftWords, u.getMem q = v.getMem q := by
  intro q hq
  have safe : fourthSafe q ∧ q ≠ addr 257 ∧ q.toNat < 0x48f7f8 := by
    simp only [leftWords, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold fourthSafe <;> decide
  exact b.inserted_keep tab out q safe.1 safe.2.1 (.inl safe.2.2)

#print axioms SecondPair.left_keep
end Alias29.U2752.HT3.Launch
