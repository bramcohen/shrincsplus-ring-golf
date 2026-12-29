import HT3LaunchInsert1282752
import LeafRetained

/-! Statement and proofs; built by the lead before landing.

The frame 128 lazy join agrees with its starting state on every retained bank word. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem LazyJoin.bank_keep {m : Mode} {h : Hash} {u w x : MachineState}
    (j : LazyJoin m h u w x (Frames.addr 128) (Frames.addr 64) 0x3c3030 0x48f450 0x48f7f8 16) :
    ∀ q, Retained.Bank q → x.getMem q = u.getMem q := by
  intro q bank
  have lo : 0x830000 ≤ q.toNat := bank.1
  have d : (0x3c3030 : Word).toNat = 0x3c3030 := by decide
  refine j.keep q ?_ ?_ (Or.inr (by omega)) (Or.inr (by omega))
  · intro h
    subst h
    exact absurd bank (by unfold Retained.Bank; decide +kernel)
  · intro h
    subst h
    exact absurd bank (by unfold Retained.Bank; decide +kernel)

#print axioms LazyJoin.bank_keep
end Alias29.U2752.HT3.Launch
