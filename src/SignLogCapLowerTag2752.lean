import SignLogCapLowerCalls2752
import SignLogCapLowerEnd2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.LogHeap.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open LowerFrames (seekPC)
open LogHeads (tagPC)
open LogHeads.Append (pointer)
set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 2000000

variable {l : Layer} {s t : MachineState} {j k n m : ℕ}
    {ps qs : Fin 128 → List Word} {ends rest : Fin 128 → Word}

theorem Resident.above (a : Resident l j n s ps ends)
    (same : ∀ p : Word, 0xc0000 ≤ p.toNat → t.getMem p = s.getMem p) :
    Resident l j n t ps ends := by
  have ptr (p : Word) (hi : 0xc0000 ≤ p.toNat) : pointer t p = pointer s p := by
    have high : 0xc0000 ≤ (alignToDword p).toNat := by rw [alignToDword_toNat]; omega
    rw [pointer,pointer,WordMem.getWord32_eq,WordMem.getWord32_eq,same _ high]
  refine ⟨a.row,a.size,a.bank.frame (fun i => ptr _ (head_span a.row i).1) ?_,a.len⟩
  intro x hx
  have ok := room_live a.valid a.size hx
  apply ptr
  rw [ok.link a.valid]
  exact (ok.bounds a.valid).1.trans (Nat.le_add_right ..)

theorem tag_finish (pc : s.pc = tagPC l) (mode : s.getReg .x7 = 0)
    (frame : TopTwins.Frame s) (low : (s.getReg .x4).toNat < 0xc0000)
    (a : Resident l j n s ps ends) (b : Resident l k m s qs rest) :
    ∃ t, Steps SignerLog.image s 3 3 t ∧ t.pc = TopSeek.loc (seekPC l) 18 ∧
      OwnerMatched.Written (seekPC l) (Tip.matched l) s t ∧
      Resident l j n t ps ends ∧ Resident l k m t qs rest := by
  have pos : s.pc = TopSeek.loc (seekPC l) (Tip.matched l + 54) :=
    pc.trans (by cases l <;> rfl)
  obtain ⟨t,run,out⟩ := OwnerMatched.Meter.finish (Tip.site l)
    (OwnerMatched.Meter.exit_at l) mode pos frame
  have same (p : Word) (hi : 0xc0000 ≤ p.toNat) : t.getMem p = s.getMem p := by
    rw [out.mem,if_neg (by intro e; rw [e] at hi; omega)]
  rw [mode] at run
  exact ⟨t,run,by rw [out.pc,OwnerMatched.destination,mode,if_pos rfl],
    out,a.above same,b.above same⟩

#print axioms Resident.above
#print axioms tag_finish
end Alias29.U2752.LogHeap.Meter
