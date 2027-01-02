import OwnerMatchedScan2752
import SignLogImage2752

/-! On all six failure-log signer sites, search the live prefix for
the first twin, update END, and select resume, seek or use. Only the
last six instructions depend on the relative branch destinations. -/
namespace Alias29.U2752.SignerLog.Twins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {b : Word} {i n m : Nat} {s t u : MachineState}

open TopTwins (charge endWord)

open OwnerMatched (Site Written Scanned destination shift)
open TopTwins (save again jump save_mem)

private def part (i k n : Nat) := ((OwnerMatched.code i).drop k).take n

private theorem installed (h : Site b i) :
    TopTwins.ScanAt image (loc b (i+43)) ∧ CodeAt image (loc b (i+54)) (part i 54 3) ∧
    CodeAt image (loc b (i+57)) (part i 57 2) ∧ CodeAt image (loc b (i+59)) (part i 59 1) := by
  -- The cap changes word 42. The scan starts at word 43.
  have suffix : CodeAt image (loc b (i+43)) ((OwnerMatched.code i).drop 43) := by
    cases h with
    | owner h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
    | lower h => cases h <;> exact CodeAt.of_take (by decide) (by decide) (by decide) rfl
  have sub (k n : Nat) (hk : k+n ≤ 17) :
      CodeAt image (loc b (i+(43+k))) (part i (43+k) n) := by
    have p := CodeAt.sub suffix k n (by rw [List.length_drop,OwnerMatched.code_length]; exact hk)
    rw [shift,Nat.add_assoc,List.drop_drop] at p
    exact p
  exact ⟨sub 0 11 (by decide),sub 11 3 (by decide),sub 14 2 (by decide),sub 16 1 (by decide)⟩

private def write (b : Word) (i : Nat) : Result :=
  { save.res with pc := .ite .eq (.reg .x7) (.c 0) (.c (loc b 18)) (.c (loc b (i+57))) }

private def resume (b : Word) (i : Nat) : Result :=
  { again.res with pc := .ite .eq (.bin .add (.reg .x7) (.c (-1))) (.c 0) (.c b) (.c (loc b (i+59))) }

private theorem code (h : Site b i) :
    symRun {} (part i 54 3) (loc b (i+54)) 3 = some (write b i) ∧
    symRun {} (part i 57 2) (loc b (i+57)) 2 = some (resume b i) ∧
    symRun {} (part i 59 1) (loc b (i+59)) 1 =
      some { jump.res with pc := .c (loc b (i+118)) } := by
  cases h with
  | owner h => cases h <;> exact ⟨rfl,rfl,rfl⟩
  | lower h => cases h <;> exact ⟨rfl,rfl,rfl⟩

theorem finish (site : Site b i) (pc : s.pc = loc b (i+54)) (h : TopTwins.Frame s) :
    ∃ t, Steps image s (charge (s.getReg .x7)) (charge (s.getReg .x7)) t ∧ Written b i s t := by
  obtain ⟨_,bk,br,bj⟩ := installed site
  obtain ⟨ek,er,ej⟩ := code site
  have saveRun := symRun_sound ek bk s pc h.validSave
  have here : (write b i).pc.eval s = if s.getReg .x7 = 0 then loc b 18 else loc b (i+57) := by
    simp only [write,E.eval,CmpOp.eval,beq_iff_eq]
  rw [Result.toState,here] at saveRun
  by_cases z : s.getReg .x7 = 0
  · rw [if_pos z] at saveRun
    rw [charge, if_pos z]
    refine ⟨_,saveRun, ?_,SymState.regsPreserved rfl s _,?_,fun p => save_mem s p _⟩
    · rw [destination, if_pos z]
      rfl
    · rw [if_pos z]
      rfl
  rw [if_neg z] at saveRun
  let a := save.res.st.toState s (loc b (i+57))
  have regA : RegsPreserved [.x16] s a := SymState.regsPreserved rfl s _
  have againRun := symRun_sound er br a rfl trivial
  have eq (x : Word) : x + 0xffffffffffffffff#64 = 0 ↔ x = 1 := by
    rw [show (0 : Word) = 1 + 0xffffffffffffffff#64 by decide]
    exact BitVec.add_left_inj _
  have there : (resume b i).pc.eval a = if a.getReg .x7 = 1 then b else loc b (i+59) := by
    simp only [← eq]
    simp only [resume,E.eval,BinOp.eval,CmpOp.eval,beq_iff_eq]
    rfl
  rw [Result.toState,there] at againRun
  rw [regA .x7 (by decide)] at againRun
  have regB (p : Word) : RegsPreserved [.x16] s (again.res.st.toState a p) :=
    regA.trans (SymState.regsPreserved (clob := [.x16]) rfl a _) (by simp) (by simp)
  by_cases one : s.getReg .x7 = 1
  · rw [if_pos one] at againRun
    rw [charge, if_neg z, if_pos one]
    refine ⟨_,saveRun.trans againRun,?_,regB _,?_,fun p => save_mem s p (loc b (i+57))⟩
    · rw [destination, if_neg z, if_pos one]
      rfl
    · simp only [if_neg z, BitVec.sub_eq_add_neg]
      rfl
  rw [if_neg one] at againRun
  rw [charge, if_neg z, if_neg one]
  let v := again.res.st.toState a (loc b (i+59))
  have jumpRun := symRun_sound ej bj v rfl trivial
  refine ⟨_,(saveRun.trans againRun).trans jumpRun,?_,?_,?_,fun p => save_mem s p (loc b (i+57))⟩
  · rw [destination, if_neg z, if_neg one]
    rfl
  · exact (regB (loc b (i+59))).trans (SymState.regsPreserved (clob := [.x16]) rfl v _) (by simp) (by simp)
  · simp only [if_neg z, BitVec.sub_eq_add_neg]
    rfl

theorem scan (site : Site b i) (pc : s.pc = loc b (i+43)) (h : TopTwins.Layout s n) :
    ∃ t k, Steps image s (k+charge (s.getReg .x7)) (k+charge (s.getReg .x7)) t ∧
      k ≤ 7*n+2 ∧ Scanned b i s t n := by
  obtain ⟨u,k,loop,bound,stop,kept,out⟩ := h.toReady.scan_shared (installed site).1 pc
  have frame : TopTwins.Frame u := by
    constructor <;> rw [kept .x4 (by decide)]
    exacts [h.frame.aligned,h.frame.room]
  rw [show loc b (i+43)+44 = loc b (i+54) from shift 11] at stop
  obtain ⟨t,steps,w⟩ := finish site stop frame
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

#print axioms finish
#print axioms scan
end Alias29.U2752.SignerLog.Twins
