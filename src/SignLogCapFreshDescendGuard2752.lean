import SignLogCapFreshDescend2752
import SignLogCapLowerAdvance2752
import SignLogLeafGuard2752

/-! See docs/reduction/FreshMeterGuard2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (seekPC)
open LogHeads.FreshDraw (RootFresh RootState drawChild peerChild root_fresh_descend_guarded)
open SignerLog.Leaf (lowerPhaseGuard)
open SignerLog.Scan.TargetStages.Issue (Prefix)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

private theorem root_clear (l : Layer) (u : MachineState)
    (lo : (seekPC l).toNat ≤ u.pc.toNat)
    (hi : u.pc.toNat < (seekPC l).toNat + 4 * 18) :
    ¬ lowerPhaseGuard l u := by
  intro hit
  cases l <;> rcases hit with pc | pc <;> rw [pc] at lo hi <;>
    first | exact absurd lo (by decide) | exact absurd hi (by decide)

theorem root_fresh_descend_guarded_installed {l : Layer} {s : MachineState} {step : Nat}
    (pc : s.pc = seekPC l) (fresh : RootFresh s 0x92040 step) (h : Hash) :
    ∃ t, Steps SignerLog.image s 13 13 t ∧
      Prefix SignerLog.image h (lowerPhaseGuard l) s t 13 ∧
      t.pc = seekPC l ∧
      t.getReg .x4 = LogHeads.FreshDraw.drawChild 0x92040 step ∧
      t.getReg .x9 = LogHeads.FreshDraw.drawChild 0x92040 step ∧
      t.getReg .x8 = LogHeads.FreshDraw.peerChild 0x92040 step ∧
      t.getReg .x13 = BitVec.ofNat 64 step ∧
      t.getReg .x14 = BitVec.ofNat 64 (step % 2) ∧
      t.getReg .x16 = 0 ∧
      TopSeek.Kept s t ∧ RootState t 0x92040 step ∧
      TopSeek.word t 0x92040 28 = 0 := by
  exact root_fresh_descend_guarded (lower_window l) pc fresh h (lowerPhaseGuard l)
    (root_clear l) (by cases l <;> decide)

#print axioms root_fresh_descend_guarded_installed
end Alias29.U2752.LogHeap.Meter
