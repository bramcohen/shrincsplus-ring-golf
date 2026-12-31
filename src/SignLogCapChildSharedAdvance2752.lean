import SignLogCapChildSharedReply2752
import SignLogCapChildSharedLink2752
import SignLogCapChildRingLink2752

/-! See docs/reduction/SignLogCapChildSharedRows2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open Alias29.U2752.SignerLog.Scan.TargetStages.RowWindow (Charge)
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 18000

variable {s t u v : MachineState} {i j k d n b : Nat} {h g : Hash}

theorem advance (h : Hash) (hdr : Tagged s) (lo : 2 ≤ j) (hi : j ≤ 45)
    (col : i < 2049) (deg : n+1 ≤ 255) (base : b = Base i j) (state : Current s b (n+1)) (first : Turn s u)
    (step : u.pc = pc 168) (port : Port u) (serial : s.getReg .x28 = w (b+256*(n+1)))
    (fit : b+256*(n+1) < 2^64) :
    ∃ t, SharedRun h u t 1 27 ∧ Called u t (u.getReg .x28 - 256) ∧ Preserved u t ∧
      t.getReg .x28 = w (b+256*n) ∧ Current t b n := by
  let v := answer h (link.res.toState u)
  let t := readLink.res.toState v
  obtain ⟨_,call,off⟩ := LogCharge.link_exact step port h
  have tag : t.getReg .x28 = w (b+256*n) := by
    rw [show t.getReg .x28 = _ from call.tag,first.serial,serial]
    change w _ - w 256 = _
    rw [w,w,bv_ofNat_sub (by omega) fit]
    congr 1
  have pack : u.getReg .x28 - 256 = w (Base i j+256*n) := by
    rw [← base]
    exact call.tag.symm.trans tag
  have run : SharedRun h u t 1 27 :=
    via (after := readLink.res.toState) (state := fun q => answer q (link.res.toState u))
      (fun q => (LogCharge.link_exact step port q).1)
      (fun _ eq => linkAnswer (hdr.move first.mem) port pack lo hi col (by omega) eq)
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

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
