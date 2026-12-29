import HT3LiveThirdReturnRightLabel

/-! Statement and proofs; built by the lead before landing.

After a kept seek step following the third return, a zero label of the right partner record before the third entry is still zero. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

theorem ThirdReturn.kept_right_label {m : Mode} {h : Hash} {s v u w y : MachineState} {j : Nat}
    (e : ThirdEntry m h s v u) (b : ThirdReturn m u w j) (kept : TopSeek.Kept w y)
    (zero : TopSeek.label v 0x4bbcb8 = 0) : TopSeek.label y 0x4bbcb8 = 0 := by
  have mem : ∀ p, y.getMem p = w.getMem p := fun p => congrFun kept.mem p
  have ey : TopSeek.label y 0x4bbcb8 = (extractWord32 (y.getMem 0x4bbcd0) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  have ew : TopSeek.label w 0x4bbcb8 = (extractWord32 (w.getMem 0x4bbcd0) 0).zeroExtend 64 := by
    unfold TopSeek.label TopSeek.word
    rfl
  have right := ThirdReturn.right_label e b
  rw [ey, mem, ← ew, right]
  exact zero

#print axioms ThirdReturn.kept_right_label
end Alias29.U2752.HT3.Launch
