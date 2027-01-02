import VerifierExtractSteps
import VerifierExtractWindow
import VerifierCombine2752
import VerifierDivideFirst

/-! Both low-strip reads of the verifier image. The cost depends only
on the descriptor's bit position. The preceding division supplies x17. -/
namespace Alias29.U2752.Verifier.Extract
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ExtractRun ExtractWindow
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000
set_option exponentiation.threshold 25000

def cost (pos : Nat) := if pos % 64 = 0 then 10 else 18

def scratch : List Reg := [.x6,.x7,.x8,.x19,.x20,.x21,.x22,.x23,.x24]

structure Done (s t : MachineState) : Prop where
  pc : t.pc = s.pc + 72
  addr : t.getReg .x19 = aA s
  shift : t.getReg .x20 = oo s
  width : t.getReg .x21 = s.getMem (s.getReg .x12 + 16)
  modulus : t.getReg .x22 = s.getMem (s.getReg .x12 + 24)
  low : t.getReg .x23 = (pair s).1
  high : t.getReg .x24 = (pair s).2
  regs : RegsPreserved scratch s t
  mem : ∀ p, t.getMem p = s.getMem p

variable {s t : MachineState} {sig : Bytes 2752} {pos n r stride : Nat}

theorem run (code : CodeAt image s.pc extract) (a : Accessible s)
    (start : (aW s).toNat = pos) (fit : pos ≤ 8*2549) :
    ∃ t, Steps image s (cost pos) (cost pos) t ∧ Done s t := by
  obtain ⟨lo, mid, hi⟩ := aligned start fit
  have first := firstTen code a lo mid
  have test : oo s = 0#64 ↔ pos % 64 = 0 := by
    rw [← offset start]
    exact ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  by_cases z : oo s = 0#64
  · rw [cost, if_pos (test.mp z)]
    refine ⟨q10 s, first, q10_taken _ z, (q10_reg _ _).trans q9_x19,
      (q10_reg _ _).trans q9_x20, (q10_reg _ _).trans q9_x21, (q10_reg _ _).trans q9_x22,
      ?_, ?_, ?_, q10_mem' _⟩
    · rw [q10_reg, q9_x23, pair, win, if_pos z]
    · rw [q10_reg, q9_x24, pair, win, if_pos z]
    · intro i other
      simp [scratch] at other
      rcases other with ⟨a,b,c,d,e,f,g,h,i⟩
      exact q10_other _ a b c d e f g h i
  · rw [cost, if_neg (mt test.mpr z)]
    refine ⟨q18 s, first.trans (lastEight code z hi), q18_pc_fall _ (q10_fall _ z),
      q18_x19, q18_x20, q18_x21, q18_x22, ?_, ?_, ?_, q18_mem _⟩
    · rw [q18_x23, pair, win, if_neg z]
    · rw [q18_x24, pair, win, if_neg z]
    · intro i other
      simp [scratch] at other
      rcases other with ⟨a,b,c,d,e,f,g,h,i⟩
      exact q18_other _ a b c d e f g h i

/-- No commitment about signature validity, the value of the high digit
or the contents of later fields is needed to load the two words. -/
theorem Done.window (d : Done s t) (buf : readBuffer s 80 2752 = sig)
    (start : (aW s).toNat = pos) (fit : pos ≤ 8*2549) :
    t.getReg .x24 ++ t.getReg .x23 = sig.extractLsb' pos 128 := by
  rw [d.low, d.high, Extract.window buf start fit]

theorem Done.digits (d : Done s t) (buf : readBuffer s 80 2752 = sig)
    (start : (aW s).toNat = pos) (fit : pos ≤ 8*2549)
    (bits : (s.getMem (s.getReg .x12 + 16)).toNat = n)
    (digit : (s.getReg .x17).toNat = sig.toNat / 256^2549 / stride % r) :
    Combine.Digits t sig r pos n stride := by
  exact ⟨by rw [Combine.width, d.width, bits], fun _ => d.window buf start fit,
    by rw [d.regs _ (by decide), digit]⟩

theorem path_at : CodeAt image 6292 extract :=
  CodeAt.sub CopyHigh.unpack_at 109 18 (by decide +kernel)

theorem fixed_run (pc : s.pc = 6004) (a : Accessible s)
    (start : (aW s).toNat = pos) (fit : pos ≤ 8*2549) :
    ∃ t, Steps image s (cost pos) (cost pos) t ∧ Done s t ∧ t.pc = 6076 := by
  obtain ⟨t, steps, endState⟩ := run (pc.symm ▸ FirstDivide.extract_at) a start fit
  exact ⟨t, steps, endState, by rw [endState.pc, pc]; rfl⟩

theorem path_run (pc : s.pc = 6292) (a : Accessible s)
    (start : (aW s).toNat = pos) (fit : pos ≤ 8*2549) :
    ∃ t, Steps image s (cost pos) (cost pos) t ∧ Done s t ∧ t.pc = 6364 := by
  obtain ⟨t, steps, endState⟩ := run (pc.symm ▸ path_at) a start fit
  exact ⟨t, steps, endState, by rw [endState.pc, pc]; rfl⟩

end Alias29.U2752.Verifier.Extract
