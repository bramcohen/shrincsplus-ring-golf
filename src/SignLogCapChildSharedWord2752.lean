import SignLogCapChildRingReplies2752
import Alias29Query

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

def Tagged (s : MachineState) := (s.getMem 4096).toNat % 256 = 231

def Early (q : Query) := q.1 = 0 ∧ (unpackWord q.2 0).toNat % 256 = 231 ∧
  2 ≤ (unpackWord q.2 1).toNat / 2^26 % 64 ∧ (unpackWord q.2 1).toNat / 2^26 % 64 ≤ 45

def Same (h g : Hash) := ∀ q, Early q → g q = h q

theorem Tagged.move (a : Tagged s) (f : Frame s t) : Tagged t := by
  unfold Tagged
  rw [f 4096 (by decide)]
  exact a

theorem field (lo : 2 ≤ j) (hi : j ≤ 45) (col : i < 2049) (deg : n ≤ 255) :
    (w (Base i j + 256*n)).toNat / 2^26 % 64 = j := by
  rw [Base,w,BitVec.toNat_ofNat]
  omega

theorem early (port : Port s) (a : Tagged s) (serial : s.getMem 4104 = w (Base i j + 256*n))
    (lo : 2 ≤ j) (hi : j ≤ 45) (col : i < 2049) (deg : n ≤ 255) :
    Early (hashInput s) := by
  let words := fun i => s.getMem (4096 + w (8*i))
  rw [hashInput_eq_mkQuery s 4096 1 le_rfl words port.input port.len (by decide) (by decide)
    (fun _ _ => rfl)]
  unfold Early
  rw [query_word 1 (by decide) _ (by decide),query_word 1 (by decide) _ (by decide)]
  change _ ∧ Tagged s ∧ 2 ≤ (s.getMem 4104).toNat / 2^26 % 64 ∧
    (s.getMem 4104).toNat / 2^26 % 64 ≤ 45
  rw [serial,field lo hi col deg]
  exact ⟨rfl,a,lo,hi⟩

end Alias29.U2752.Signer.Scan.RingRows.RecordBound.Shared
