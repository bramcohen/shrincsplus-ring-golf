import SignLogCapLowerLayout2752
import SignLogCapLowerRecord2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open Tip (matched)
open LowerFrames (seekPC tipPC)
open TopHash
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2400000

variable {l : Layer} {s v : MachineState} {m n b c : Nat} {h : Hash}

theorem bind_deep (tab : HT3.Matched.Table s n m) (zero : s.getReg .x7 = 0)
    (deep : parent s ≠ s.getReg .x6) (f : Frame s v)
    (run : FixedSegment SignerLog.image h (fun u => u = pending l v) s b c) :
    ∃ t, FixedSegment SignerLog.image h (fun u => u = t) s b (c + (7*n+10)) ∧
      Scanned (seekPC l) (matched l) (resumed l (pending l v)) t n := by
  have mode := (f.regs .x7 (by decide)).trans zero
  have below : parent v ≠ v.getReg .x6 := by
    have frame := tab.space.nodeFrame
    have size : MEMORY_BYTES < 2^64 := by decide
    have hi := frame.hi
    have lo := frame.lo
    have gap : 0x2060 ≤ (s.getReg .x4 + 16).toNat := by
      rw [BitVec.toNat_add_of_lt (by change (s.getReg .x4).toNat + 16 < 2^64; omega)]
      omega
    rw [TopHash.parent,f.regs .x4 (by decide),f.mem _ (.inr gap),f.regs .x6 (by decide)]
    exact deep
  obtain ⟨t,k,path,cost,out⟩ := stored_deep l (moved tab f) mode below
  refine ⟨t,run.bind (b' := 0) (o' := 7*n+10) ?_,out⟩
  intro u eq
  subst u
  exact (FixedSegment.steps path (FixedSegment.next
    (post := fun w => w = t) (s := t) (h := h) rfl)).weaken le_rfl cost

theorem pair_deep (q : Hash) (pc : s.pc = TopSeek.loc (seekPC l) (matched l))
    (ready : PairReady s) (tab : HT3.Matched.Table s n m) (zero : s.getReg .x7 = 0)
    (deep : parent s ≠ s.getReg .x6) :
    ∃ t v, FixedSegment SignerLog.image q (fun u => u = t) s 1 (69 + 7*n) ∧
      Parsed s v (q (packet (pairWords s))) (s.getReg .x17) (s.getReg .x18) ∧
      Scanned (seekPC l) (matched l) (resumed l (pending l v)) t n := by
  obtain ⟨v,run,out,_⟩ := pair_record q pc ready tab.space
  obtain ⟨t,path,endState⟩ := bind_deep tab zero deep out.toFrame run
  exact ⟨t,v,path.weaken le_rfl (by omega),out,endState⟩

theorem leaf_deep (q : Hash) (pc : s.pc = tipPC l) (ready : TipReady s)
    (tab : HT3.Matched.Table s n m) (zero : s.getReg .x7 = 0)
    (deep : parent s ≠ s.getReg .x6) :
    ∃ t v, FixedSegment SignerLog.image q (fun u => u = t) s (Tip.blocks l) (103 + 7*n) ∧
      Tip.Draw.Reduced q l s v ∧
      Scanned (seekPC l) (matched l) (resumed l (pending l v)) t n := by
  obtain ⟨v,run,out,_⟩ := leaf_record q pc ready tab.space
  obtain ⟨t,path,endState⟩ := bind_deep tab zero deep out.frame run
  have bound : Tip.Meter.tailCost l ≤ 31 := by cases l <;> decide
  exact ⟨t,v,path.weaken le_rfl (by omega),out,endState⟩

#print axioms bind_deep
#print axioms pair_deep
#print axioms leaf_deep
end Alias29.U2752.OwnerMatched.Meter
