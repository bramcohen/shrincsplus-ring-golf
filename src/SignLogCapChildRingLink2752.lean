import SignLogCapChildRingTurn2752
import SignLogCapChildRingReplies2752

/-! See docs/reduction/SignLogCapChildRingBounds2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 15000

variable {s t u v : MachineState} {i j k d n b : Nat}

open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)

structure Current (s : MachineState) (b n : Nat) : Prop where
  wide : Fits s 135
  narrow : s.getReg .x28 = s.getReg .x29 → Fits s 131
  rad : s.getReg .x3 = 131 ∨
    (s.getReg .x3 = 135 ∧ n = 35 ∧ w (b + 256*34) ≠ s.getReg .x29)

theorem Fits.widen (f : Fits s 131) : Fits s 135 := by
  unfold Fits at *
  omega

theorem stepLink (h : Hash) (state : Current s b (n+1)) (first : Turn s u)
    (step : u.pc = pc 168) (port : Port u) (serial : s.getReg .x28 = w (b+256*(n+1)))
    (fit : b+256*(n+1) < 2^64) :
    ∃ t, Charge h u t 1 27 ∧ Called u t (u.getReg .x28 - 256) ∧ Preserved u t ∧
      t.getReg .x28 = w (b+256*n) ∧ Current t b n := by
  let v := answer h (link.res.toState u)
  let t := readLink.res.toState v
  obtain ⟨run,call,off⟩ := LogCharge.link_exact step port h
  have tag : t.getReg .x28 = w (b+256*n) := by
    rw [show t.getReg .x28 = _ from call.tag,first.serial,serial]
    change w _ - w 256 = _
    rw [w,w,bv_ofNat_sub (by omega) fit]
    congr 1
  have r : v.getReg .x3 = s.getReg .x3 := first.rad
  have nz : v.getReg .x3 ≠ 0 := by
    rw [r]
    rcases state.rad with a|⟨a,_⟩ <;> rw [a] <;> decide
  have bound : Fits t (s.getReg .x3).toNat := by
    rw [← r]
    exact linkBound v port.output nz
  refine ⟨t,run,call,offPacket off,tag,?_,?_,.inl rfl⟩
  · rcases state.rad with a|⟨a,_⟩ <;> rw [a] at bound
    · exact Fits.widen bound
    · exact bound
  · intro eq
    rcases state.rad with a|⟨_,idx,ne⟩
    · rw [a] at bound
      exact bound
    · exfalso
      apply ne
      rw [show 34 = n by omega,← tag,eq]
      exact (call.reg .x29 (by decide)).trans (first.reg .x29 (by decide))

end Alias29.U2752.Signer.Scan.RingRows.RecordBound
