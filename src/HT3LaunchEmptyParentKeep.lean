import HT3LaunchLazyJoin2752

/-! Statement and proofs; built by the lead before landing.

The empty-parent insertion leaves the saved STEP and CUR words of the node unchanged. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (Fits divisor)
open TopSeek
open LeafMark (Mode Runs)
set_option autoImplicit false

theorem EmptyParent.keep_at {m : Mode} {v z u : MachineState} {node up dest l r : Word}
    {a : BitVec 256} {p : Nat} (e : EmptyParent v node up dest p)
    (b : SiblingPair m v z node l r) (w : EmptyUpdate z u dest l r a p) (d : Word)
    (pos : 0 < d.toNat) (lt : d.toNat < 64) : u.getMem (node + d) = z.getMem (node + d) := by
  have mem : MEMORY_BYTES < 2^64 := by decide
  have hi := e.nodeSpan.hi
  have lo := e.nodeSpan.lo
  have before := e.before
  have nonwrap : (node + d).toNat = node.toNat + d.toNat :=
    BitVec.toNat_add_of_lt (by omega)
  refine w.keep _ ?_ (.inr (by omega)) (.inl (by omega))
  rw [b.frame]
  intro h
  have := congrArg BitVec.toNat h
  omega

theorem EmptyParent.keep_step {m : Mode} {v z u : MachineState} {node up dest l r : Word}
    {a : BitVec 256} {p : Nat} (e : EmptyParent v node up dest p)
    (b : SiblingPair m v z node l r) (w : EmptyUpdate z u dest l r a p) :
    u.getMem (node + 16) = z.getMem (node + 16) :=
  e.keep_at b w 16 (by decide) (by decide)

theorem EmptyParent.keep_cursor {m : Mode} {v z u : MachineState} {node up dest l r : Word}
    {a : BitVec 256} {p : Nat} (e : EmptyParent v node up dest p)
    (b : SiblingPair m v z node l r) (w : EmptyUpdate z u dest l r a p) :
    u.getMem (node + 24) = z.getMem (node + 24) :=
  e.keep_at b w 24 (by decide) (by decide)

#print axioms EmptyParent.keep_step
#print axioms EmptyParent.keep_cursor
end Alias29.U2752.HT3.Launch
