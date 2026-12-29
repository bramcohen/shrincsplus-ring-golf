import SignLogCapRestore2752

/-! See docs/reduction/SignLogCapFailure2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog.Scan (Both FailureAt')
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2754.Calls.Digest (Stage)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

theorem StableWord.safe {x : Word} (hx : StableWord x) : ¬ SignerLog.Refusal.Region x := by
  intro h
  have b := history_band h
  rcases hx with hx|cell
  case inr => have := cell.bounds; omega
  rcases hx with (d|d)|d|(rfl|rfl)|pack
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at d
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> exact absurd b (by decide)
  · omega
  · unfold Signer.Scan.SavedPath.region at d
    omega
  · exact absurd b (by decide)
  · exact absurd b (by decide)
  · have := pack.bounds; omega

theorem failure {entry tree s : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : ℕ} {p : Place} {f : Stage}
    (w : Windows SignerLog.image) (site : FailureAt' s p f)
    (base : s.getReg .x2 = 0x18d0) (live : Active i j) (order : j ≤ i)
    (ix : s.getMem 0x18d0 = BitVec.ofNat 64 (i+1)) (paid : (s.getMem 0x18d8).toNat = j+1)
    (len : fs.length = j) (both : Both fs s) (d : Carry entry tree h mark s) :
    FixedSegment SignerLog.image h (Cut (Ready entry tree h mark) (i+1) (j+1)) s 0 50 := by
  obtain ⟨k,cap,t,run,pc,sp,ok,mem⟩ :=
    SignerLog.Scan.write site base both (by have := live.1; omega)
  have ix' : t.getMem 0x18d0 = BitVec.ofNat 64 (i+1) :=
    (mem _ (fun r => absurd (history_band r) (by decide))).trans ix
  have paid' : (t.getMem 0x18d8).toNat = j+1 := by
    rw [mem _ (fun r => absurd (history_band r) (by decide)),paid]
  have data : Carry entry tree h mark t := d.transfer fun x hx => mem x hx.safe
  have a := after_write (fs := (p,f) :: fs) pc sp (by unfold Active at live; omega) ix' paid'
    (Nat.succ_le_succ order) (congrArg Nat.succ len) ok data
  exact (FixedSegment.steps run (a.finish w h)).weaken le_rfl (by omega)

#print axioms StableWord.safe
#print axioms failure
end Alias29.U2752.LogCap
