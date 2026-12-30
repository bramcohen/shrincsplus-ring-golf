import SignLogCapLowerDebit2752
import SignLogCapLowerTable2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (count addr)
open TopSeek.Deep (Changed)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t : MachineState} {j k step r : Nat} {p w : Word}

theorem Room.source (a : Room l j p) (hi : j < count l) : TopHash.Span p 16 := by
  have b := a.bounds hi
  have limit : 0xfcf000 ≤ MEMORY_BYTES := by decide
  exact ⟨by omega,by omega,a.align⟩

theorem Bounds.sources (a : Bounds l j k step r s) (ports : TopHash.Ports s)
    (space : TopHash.Span (s.getReg .x4) 64) (out : Changed s t w)
    (peer : live l j (width step) p)
    (x : t.getReg .x17 = if s.getReg .x14 != 0 then p else record l k (step/2))
    (y : t.getReg .x18 = if s.getReg .x14 != 0 then record l k (step/2) else p) :
    TopHash.PairReady t := by
  have lt := a.ht
  have size : width step ≤ capacity l j := by unfold width; omega
  have next : step/2+1 ≤ capacity l k := by rw [a.same]; omega
  have left := (room_live a.peer size peer).source a.peer
  have right := (room_live a.draw next (latest l k (step/2))).source a.draw
  refine ⟨⟨(out.regs _ (by decide)).trans ports.mode,
    (out.regs _ (by decide)).trans ports.src,(out.regs _ (by decide)).trans ports.bytes,
    (out.regs _ (by decide)).trans ports.dst,(out.regs _ (by decide)).trans ports.radix⟩,
    ?_,?_,?_,?_⟩
  · rw [out.frame,out.regs .x6 (by decide)]; exact a.deep
  · rw [out.frame]; exact space
  · rw [x]; split <;> assumption
  · rw [y]; split <;> assumption

#print axioms Room.source
#print axioms Bounds.sources
end Alias29.U2752.LogHeap.Meter
