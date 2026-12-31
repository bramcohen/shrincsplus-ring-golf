import HT3LaunchLazyJoin2752
import HT3LaunchGroupJoin2752

/-! Statement and proofs; built by the lead before landing.

After a matched return, every memory word between the tree words and the destination of the update that
is outside the two parent writes of the frame is unchanged. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {h : Hash} {v z u : MachineState} {j p : Nat} {up d l r : Word}

theorem join_keep_below (out : LazyJoin m h v z u (addr j) up d l r p) (q : Word)
    (lo : 0x2060 ≤ q.toNat) (hi : q.toNat < d.toNat) (skip : q ∉ parentWrites j) :
    u.getMem q = v.getMem q := by
  simp only [parentWrites,List.mem_cons,List.not_mem_nil,or_false,not_or] at skip
  exact out.keep q skip.1 skip.2 (.inr lo) (.inl hi)

#print axioms join_keep_below
end Alias29.U2752.HT3.Launch.Group
