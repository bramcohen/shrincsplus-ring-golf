import SignLogPairCall2752

/-! See docs/reduction/SignLogNonroot2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC cut addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open TopSeek (loc)
open Tip (matched codeBase)
open TopHash (pairState pairWords PairReady)
open OwnerMatched (at_entry request)
open TopTwins (charge endWord)
variable {l : Layer} {s t u : MachineState} {n m : Nat} {h : Hash}

theorem charge_le (x : Word) : charge x ≤ 6 := by
  unfold charge
  split_ifs <;> decide

theorem scan_twins (oracle : Hash) (pc : s.pc = loc (seekPC l) (matched l+43))
    (h : TopTwins.Layout s n) :
    ∃ t k, Prefix image oracle (stop l) s t (k+charge (s.getReg .x7)) ∧
      TracePrefix oracle (stop l) s t (k+charge (s.getReg .x7)) [] ∧ k ≤ 7*n+2 ∧
      OwnerMatched.Scanned (seekPC l) (matched l) s t n := by
  let base := loc (seekPC l) (matched l+43)
  let xs := TopTwins.code.take 11
  have localCode : TopTwins.ScanAt (slice base xs) base :=
    slice_at (by unfold base; cases l <;> decide) (by unfold base; cases l <;> decide)
      (by unfold base xs; cases l <;> decide)
  have placed : TopTwins.ScanAt image base := by
    have a := CodeAt.sub (new_block l) 43 11 (by rw [OwnerMatched.code_length]; decide)
    rw [OwnerMatched.shift] at a
    exact a
  have clear : ∀ a : MachineState, base.toNat ≤ a.pc.toNat →
      a.pc.toNat < base.toNat + 4 * xs.length → ¬ stop l a := by
    intro a lo hi
    have band := And.intro lo hi
    unfold base xs at band
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  obtain ⟨u,k,loop,bound,atEnd,kept,out⟩ := h.toReady.scan_shared localCode pc
  obtain ⟨p,q⟩ := (slice_run placed clear loop).2.sound oracle
  have frame : TopTwins.Frame u := by
    constructor <;> rw [kept .x4 (by decide)]
    exacts [h.frame.aligned,h.frame.room]
  have pos : u.pc = loc (seekPC l) (matched l+54) := atEnd.trans (OwnerMatched.shift 11)
  obtain ⟨t,steps,w⟩ := OwnerMatched.finish (Tip.site l) pos frame
  have ok : Walk.test (nonrootBlocks l) 6 u.pc := by rw [pos]; cases l <;> decide +kernel
  have done := (Walk.transfer l (old_blocks l) (new_blocks l) ok steps (charge_le _)).2
  rw [kept .x7 (by decide)] at done
  obtain ⟨r,c⟩ := done.sound oracle
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [w.mem,kept .x4 (by decide),if_pos rfl,endWord,endWord,
      kept .x4 (by decide),kept .x8 (by decide),h.unchanged out]
  refine ⟨t,k,p.trans r,q.trans c,bound,by rw [w.pc,kept .x7 (by decide)],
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

end Alias29.U2752.SignerLog.Scan.PathWindow
