import SignLogHT3WalkRecords2752
import Top2752ScanRep

/-! Statement and proofs; built by the lead before landing.

A whole record of the current list of a represented frame is one of its numbered slots. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

theorem inList_slot {s : MachineState} {j : Nat} {p : Word} {es : List Alias29.U2752.Top.Ent}
    {lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat} {c : Nat}
    (inl : InList s j p) (node : Alias29.U2752.Top.Mem.Node s j es lr c) :
    ∃ i, i < es.length ∧ p = Alias29.U2752.Top.Mem.slotAt j i := by
  have h0 : Alias29.U2752.Top.Mem.frameAt j 0 = frame j := by
    simp [Alias29.U2752.Top.Mem.frameAt, frame, Alias29.U2752.HT3.Frames.addr,
      Alias29.U2752.HT3.Frames.w]
  have hs : listStart s j = Alias29.U2752.Top.Mem.startOf s j := by
    simp only [listStart, Alias29.U2752.Top.Mem.startOf, Alias29.U2752.Top.Mem.half, h0]
  have he : listEnd s j = Alias29.U2752.Top.Mem.endOf s j := by
    simp only [listEnd, Alias29.U2752.Top.Mem.endOf, Alias29.U2752.Top.Mem.half, h0]
  obtain ⟨i, hp, hle⟩ := inl
  have st := node.start
  have fi := node.finish
  rw [hs] at hp hle
  rw [he] at hle
  refine ⟨i, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [Alias29.U2752.Top.Mem.slotAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)]
  omega

#print axioms inList_slot
end Alias29.U2752.SignerLog.HT3Walk
