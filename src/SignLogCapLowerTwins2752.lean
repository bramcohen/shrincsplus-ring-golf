import SignLogCapLowerEnd2752

/-! See docs/reduction/LogCapLowerMeter2752.md. -/
namespace Alias29.U2752.OwnerMatched.Meter
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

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

#print axioms scan
end Alias29.U2752.OwnerMatched.Meter
