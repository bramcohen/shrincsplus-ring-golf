import SignLogCapLowerEnd2752
import SignLogHeadCalls2752
import SignLogCapLowerFields2752

namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
set_option maxRecDepth 26000
set_option maxHeartbeats 2700000

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
variable {b : Word} {i n m : Nat} {s t u : MachineState}

open TopTwins (charge endWord)

theorem scan (site : Site b i) (installed : CodeAt SignerLog.image (loc b (i+54)) (((code i).drop 54).take 3))
    (scanAt : TopTwins.ScanAt SignerLog.image (loc b (i+43)))
    (zero : s.getReg .x7 = 0) (pc : s.pc = loc b (i+43)) (h : TopTwins.Layout s n) :
    ∃ t k, Steps SignerLog.image s (k+charge (s.getReg .x7)) (k+charge (s.getReg .x7)) t ∧
      k ≤ 7*n+2 ∧ Scanned b i s t n := by
  obtain ⟨u,k,loop,bound,stop,kept,out⟩ := h.toReady.scan_shared scanAt pc
  have frame : TopTwins.Frame u := by
    constructor <;> rw [kept .x4 (by decide)]
    exacts [h.frame.aligned,h.frame.room]
  rw [show loc b (i+43)+44 = loc b (i+54) from shift 11] at stop
  obtain ⟨t,steps,w⟩ := finish site installed ((kept .x7 (by decide)).trans zero) stop frame
  rw [kept .x7 (by decide)] at steps
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [w.mem,kept .x4 (by decide),if_pos rfl,endWord,endWord,
      kept .x4 (by decide),kept .x8 (by decide),h.unchanged out]
  refine ⟨t,k,loop.trans steps,bound,by rw [w.pc,kept .x7 (by decide)],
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
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall
open LowerFrames (seekPC)
open LogHeads (appendPC append_call appending)
variable {l : Layer} {s : MachineState} {n : Nat}

def resumed (l : Layer) (s : MachineState) :=
  ((LogHeads.Append.loaded (appending l s)).setReg .x16 (LogHeads.Append.pointer s (s.getReg .x4))).setPC (appendPC l + 4)

theorem deeper (pc : s.pc = appendPC l) (frame : TopHash.Span (s.getReg .x4) 64)
    (deep : LogHeads.Append.parent s ≠ s.getReg .x6) :
    Steps SignerLog.image s 5 5 (resumed l s) := by
  have valid := frame.valid 20 4 (by decide) (by decide) (by decide)
  have start := frame.valid 0 4 (by decide) (by decide) (by decide)
  rw [show s.getReg .x4 + 0 = s.getReg .x4 from BitVec.add_zero _] at start
  have run := LogHeads.Append.deeper (s := appending l s) LogHeads.Append.entrySite
    rfl valid start deep
  rw [show (appending l s).getReg .x1 &&& ~~~1#64 = appendPC l + 4 by
    change (appendPC l + 4) &&& ~~~1#64 = _
    cases l <;> decide] at run
  exact (append_call pc).trans run

theorem deep_save (pc : s.pc = appendPC l) (frame : TopHash.Span (s.getReg .x4) 64)
    (deep : LogHeads.Append.parent s ≠ s.getReg .x6) (zero : s.getReg .x7 = 0)
    (layout : TopTwins.Layout (resumed l s) n) :
    ∃ t k, Steps SignerLog.image s k k t ∧ k ≤ 7*n + 10 ∧
      Scanned (seekPC l) (Tip.matched l) (resumed l s) t n := by
  have pos : (resumed l s).pc = TopSeek.loc (seekPC l) (Tip.matched l + 43) := by
    cases l <;> rfl
  have mode : (resumed l s).getReg .x7 = 0 := zero
  obtain ⟨t,k,path,cost,w⟩ := Meter.scan (Tip.site l) (exit_at l) (twins l) mode pos layout
  rw [mode,show TopTwins.charge 0 = 3 from rfl] at path
  exact ⟨t,_,(deeper pc frame deep).trans path,by omega,w⟩
end

section
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open Signer.Scan.Attached.Route.LowerCall.Tip (matched)
open LowerFrames (seekPC)
open TopHash (slot start parent)
variable {l : Layer} {s t : MachineState} {m n : Nat}

private theorem of_regs (h : HT3.Matched.Table s n m)
    (cur : t.getReg .x16 = start s) (dst : t.getReg .x8 = slot s)
    (frame : t.getReg .x4 = s.getReg .x4) : TopTwins.Layout t n := by
  refine ⟨⟨?_,?_,?_⟩,?_,?_⟩
  · rw [cur]; exact h.aligned
  · rw [cur,dst]; exact h.count
  · rw [dst]; exact h.space.dest.hi
  · rw [frame]; exact h.space.nodeFrame.align
  · rw [frame,cur]
    exact (Nat.add_le_add (Nat.le_refl _) (show 8 ≤ 64 by decide)).trans h.before

theorem layout (l : Layer) (h : HT3.Matched.Table s n m) :
    TopTwins.Layout (resumed l (pending l s)) n := by
  have cur : (resumed l (pending l s)).getReg .x16 = start s := (node l h.space).1
  have dst : (resumed l (pending l s)).getReg .x8 = slot s := rfl
  have frame : (resumed l (pending l s)).getReg .x4 = s.getReg .x4 := rfl
  exact of_regs h cur dst frame

theorem moved (h : HT3.Matched.Table s n m) (f : TopHash.Frame s t) :
    HT3.Matched.Table t n m := by
  obtain ⟨space,pos,md⟩ := h.space.move f
  have reg := f.regs .x4 (by decide)
  have eq : start t = start s := by
    rw [start,start,reg,f.mem _ (.inr h.space.nodeFrame.lo)]
  exact ⟨space,by rw [reg,eq]; exact h.before,by rw [eq]; exact h.aligned,
    by rw [eq,pos]; exact h.count,h.fit,md.trans h.modEq⟩

theorem stored_deep (l : Layer) (h : HT3.Matched.Table s n m) (zero : s.getReg .x7 = 0)
    (deep : parent s ≠ s.getReg .x6) :
    ∃ t k, Steps SignerLog.image (pending l s) k k t ∧ k ≤ 7*n + 10 ∧
      Scanned (seekPC l) (matched l) (resumed l (pending l s)) t n := by
  refine deep_save (l := l) (s := pending l s) rfl h.space.nodeFrame ?_ zero (layout l h)
  rw [(node l h.space).2]
  exact deep
end

end Alias29.U2752.OwnerMatched.Meter
