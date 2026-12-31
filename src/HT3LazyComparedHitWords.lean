import HT3LazyComparedHitPair
import HT3LazyComparedHitStep
import HT3LaunchEmptyParentKeep

/-! Statement and proofs; built by the lead before landing.

After a comparison whose two labels agree, the empty-parent insertion leaves the STEP word equal to one and the CUR word equal to the left address plus 32. -/
namespace Alias29.U2752.HT3.Launch.Group
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Frames (addr)
open TopSeek
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {v z u : MachineState} {j : Nat} {l r up dest : Word} {a : BitVec 256}
  {p : Nat}

theorem Compared.hit_cursor_after (c : Compared m v z j l r)
    (hit : TopSeek.label v r = TopSeek.label v l) (e : EmptyParent v (addr j) up dest p)
    (update : EmptyUpdate z u dest l r a p) : TopSeek.word u (addr j) 28 = l + 32 := by
  have b := c.hit_pair hit
  have same : TopSeek.word u (addr j) 28 = TopSeek.word z (addr j) 28 := by
    unfold TopSeek.word
    have al : alignToDword (BitVec.ofNat 64 28) = 24 := by decide
    rw [al, e.keep_cursor b update]
  rw [same]
  exact b.cursor

theorem Compared.hit_step_after (c : Compared m v z j l r)
    (hit : TopSeek.label v r = TopSeek.label v l) (e : EmptyParent v (addr j) up dest p)
    (update : EmptyUpdate z u dest l r a p) : TopSeek.word u (addr j) 24 = 1 := by
  have same : TopSeek.word u (addr j) 24 = TopSeek.word z (addr j) 24 := by
    unfold TopSeek.word
    have al : alignToDword (BitVec.ofNat 64 24) = 24 := by decide
    rw [al, e.keep_cursor (c.hit_pair hit) update]
  rw [same]
  exact c.hit_step hit

#print axioms Compared.hit_cursor_after
#print axioms Compared.hit_step_after
end Alias29.U2752.HT3.Launch.Group
