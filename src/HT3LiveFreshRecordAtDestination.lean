import HT3LiveFreshSavedRecord

/-! Statement and proofs; built by the lead before landing.

At a fresh tip, a saved hash entry that follows its six-step entry leaves a complete tip record at the
destination of the tip. -/
namespace Alias29.U2752.HT3.Launch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark (Mode)
set_option autoImplicit false

variable {m : Mode} {v : MachineState} {node par buf head dest : Word}

theorem FreshTip.record_at_destination (tip : FreshTip m v node par buf head dest)
    {t u : MachineState} {a : BitVec 256} (ptr : t.getReg .x4 = node) (kept : TopSeek.Kept v t)
    (saved : TopHash.Saved t u a 0 0 1) : TipRecord u dest a := by
  have frame : t.getReg .x4 = v.getReg .x4 := ptr.trans tip.frame.symm
  have read (p : Word) : t.getMem p = v.getMem p := congrFun kept.mem p
  have slot : TopHash.slot t = dest := by
    rw [TopHash.slot,frame,read]
    exact tip.slot
  have record := saved.fresh_tip_record
  rw [slot] at record
  exact record

#print axioms FreshTip.record_at_destination
end Alias29.U2752.HT3.Launch
