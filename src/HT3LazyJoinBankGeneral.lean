import HT3LazyComparedParentBankApart
import HT3LaunchLazyJoin2752

/-! Statement and proofs; built by the lead before landing.

A lazy join leaves every retained bank word unchanged. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LazyJoin.bank_keep_general {m : Mode} {h : Hash} {v z u : MachineState} {j : Nat}
    {up d l r : Word} {p : Nat} (out : LazyJoin m h v z u (addr j) up d l r p)
    (lo : 1 ≤ j) (hi : j < 824) (slot : slotOK d) :
    ∀ q, Retained.Bank q → u.getMem q = v.getMem q := by
  intro q bank
  have apart := parent_bank_apart lo hi bank
  simp only [parentWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at apart
  have b1 := bank.1
  have s1 := slot.2.1
  exact out.keep q apart.1 apart.2 (.inr (by omega)) (.inr (by omega))

#print axioms LazyJoin.bank_keep_general
end Alias29.U2752.HT3.Launch.Group
