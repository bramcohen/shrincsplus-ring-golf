import SignLogCapPairScan2752

/-! Keep the ordinary cycles through the physical scan. See A5Reach2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree)
open TargetStages.Issue (Prefix TracePrefix ownerStop)
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
variable {l : Tree} {s t u : MachineState} {n m : Nat} {h : Hash}

theorem physicalScan (oracle : Hash) (pc : s.pc = loc (l.seek) (90+43))
    (h : TopTwins.Layout s n) :
    ∃ t k, Prefix image oracle ownerStop s t (k+charge (s.getReg .x7)) ∧
      TracePrefix oracle ownerStop s t (k+charge (s.getReg .x7)) [] ∧ k ≤ 7*n+2 ∧
      Steps image s (k+charge (s.getReg .x7)) (k+charge (s.getReg .x7)) t ∧
      OwnerMatched.Scanned (l.seek) 90 s t n := by
  let base := loc (l.seek) (90+43)
  let xs := TopTwins.code.take 11
  have localCode : TopTwins.ScanAt (slice base xs) base :=
    slice_at (by unfold base; cases l <;> decide) (by unfold base; cases l <;> decide)
      (by unfold base xs; cases l <;> decide)
  have placed : TopTwins.ScanAt image base := by
    unfold base
    cases l <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have clear : ∀ a : MachineState, base.toNat ≤ a.pc.toNat →
      a.pc.toNat < base.toNat + 4 * xs.length → ¬ ownerStop a := by
    intro a lo hi
    have band := And.intro lo hi
    unfold base xs at band
    rintro (e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  obtain ⟨u,k,loop,bound,atEnd,kept,out⟩ := h.toReady.scan_shared localCode pc
  obtain ⟨p,q⟩ := (slice_run placed clear loop).2.sound oracle
  have frame : TopTwins.Frame u := by
    constructor <;> rw [kept .x4 (by decide)]
    exacts [h.frame.aligned,h.frame.room]
  have pos : u.pc = loc (l.seek) (90+54) := atEnd.trans (OwnerMatched.shift 11)
  obtain ⟨t,steps,w⟩ := OwnerMatched.finish (site l) pos frame
  have ok : OwnerWalk.test (tailBlocks l) 6 u.pc := by rw [pos]; cases l <;> decide +kernel
  obtain ⟨finish,done⟩ := OwnerWalk.transfer (tail_old l) (tail_new l) ok steps (charge_le' _)
  rw [kept .x7 (by decide)] at done finish
  obtain ⟨r,c⟩ := done.sound oracle
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [w.mem,kept .x4 (by decide),if_pos rfl,endWord,endWord,
      kept .x4 (by decide),kept .x8 (by decide),h.unchanged out]
  refine ⟨t,k,p.trans r,q.trans c,bound,((slice_run placed clear loop).1.trans finish),
    by rw [w.pc,kept .x7 (by decide)],
    kept.trans w.regs (fun _ h => h) (by decide),?_,?_,?_,u,out,w.regs _ (by decide),?_⟩
  · rw [w.cursor,kept .x7 (by decide),kept .x8 (by decide)]
  · rw [word,endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := h.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [word,endWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro z hz
    rw [w.mem,kept .x4 (by decide),if_neg hz]

#print axioms physicalScan
end Alias29.U2752.SignerLog.Scan.PathWindow.OwnerPair
