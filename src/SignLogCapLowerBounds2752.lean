import SignLogCapLowerRow2752
import SignLogCapLowerSpatial2752
import SignLogCapLowerLedger2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count w)
open TopSeek (Span startAt current displacement)
open TopSeek.Deep (RowReady)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Layer} {j k r step i : ℕ} {s : MachineState}

def width (step : ℕ) := step/2 + step%2

structure Bounds (l : Layer) (j k step r : ℕ) (s : MachineState) : Prop where
  peer : j < count l
  draw : k < count l
  same : capacity l k = capacity l j
  ht : step < 2*capacity l j
  le : r ≤ width step
  mode : s.getReg .x7 = 0
  deep : s.getReg .x4 ≠ s.getReg .x6
  frame : Span (s.getReg .x4) 64
  peerSpan : Span (s.getReg .x8) 64
  drawSpan : Span (s.getReg .x9) 64
  peerBase : startAt s .x8 = lists l j
  drawBase : startAt s .x9 = lists l k
  index : s.getReg .x13 = w step
  parity : s.getReg .x14 = w (step%2)
  cur : s.getReg .x16 = record l j r

theorem Bounds.offset (a : Bounds l j k step r s) :
    displacement s = w (32*(step/2)) := by
  have := past a.peer
  have := a.ht
  apply BitVec.eq_of_toNat_eq
  rw [displacement,a.index]
  simp only [w,BitVec.toNat_ofNat,BitVec.toNat_shiftLeft,BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq,Nat.shiftRight_eq_div_pow]
  omega

theorem Bounds.current (a : Bounds l j k step r s) :
    TopSeek.current s = record l k (step/2) := by
  rw [TopSeek.current,a.drawBase,a.offset]
  rfl

theorem Bounds.limit (a : Bounds l j k step r s) :
    TopSeek.limit s = record l j (width step) := by
  rw [TopSeek.limit,a.peerBase,a.offset,a.parity,record,width,Nat.mul_add,BitVec.add_assoc]
  simp only [w,BitVec.ofNat_add]
  have eq : (BitVec.ofNat 64 (step%2) <<< (5 : Nat)) = BitVec.ofNat 64 (32*(step%2)) := by
    rcases show step%2=0 ∨ step%2=1 by omega with h|h <;> rw [h] <;> decide
  rw [eq]

theorem Bounds.position (a : Bounds l j k step r s) (i : ℕ) :
    TopSeek.slot s i = record l j (r+i) := by
  rw [TopSeek.slot,a.cur,record,record,Nat.mul_add,BitVec.add_assoc]
  simp only [w,BitVec.ofNat_add]

theorem Bounds.ready (a : Bounds l j k step r s) : RowReady s (width step-r) := by
  have lt := a.ht
  have le := a.le
  have size : width step ≤ capacity l j := by unfold width; omega
  have pos := record_num a.peer (le.trans size)
  have hi := past a.peer
  have align := (list_span a.peer.le).2.2
  have within : step/2 < capacity l k := by rw [a.same]; omega
  have ok := room_live a.draw (show step/2+1 ≤ capacity l k from within)
    (latest l k (step/2))
  refine ⟨a.mode,a.deep,a.frame,a.peerSpan,a.drawSpan,?_,?_,?_⟩
  · rw [a.current]
    exact ⟨ok.align,(ok.bounds a.draw).2.trans (by decide)⟩
  · unfold Span MEMORY_BYTES
    rw [a.cur,pos]
    omega
  · rw [a.limit,a.cur,pos,record_num a.peer size]
    omega

#print axioms Bounds.current
#print axioms Bounds.limit
#print axioms Bounds.position
#print axioms Bounds.ready
end Alias29.U2752.LogHeap.Meter
