import DivideFacts
import VerifierCopyEntry

/-! Recover exact cycles and the doubleword frame of the verifier's
division loop. The nine instructions include one DIVU and one REMU. -/
namespace Alias29.U2752.Verifier.FirstDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open DivideMem DivideLoop DivideBody DivideRun CopyHigh
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

variable {s t u : MachineState} {m d r : Nat}

theorem prologue_at : CodeAt image 5936 prologueCode := CodeAt.sub divide_at 0 4 (by decide)
theorem loop_at : CodeAt image 5952 loopCode := CodeAt.sub divide_at 4 9 (by decide)
theorem trim_at : CodeAt image 5988 trimCode := CodeAt.sub divide_at 13 4 (by decide)

theorem step {pc : Word} {code : Code} (hc : CodeAt image pc code)
    (k : Nat) (i : Instr) (here : s.pc = pc + BitVec.ofNat 64 (4*k))
    (dec : code[k]?.bind decodeInstruction = some (.base i))
    (exec : ordinaryStep s (.base i) = some t) :
    Steps image s 1 (instructionCycles (.base i)) t := by
  cases e : code[k]? with
  | none => rw [e] at dec; cases dec
  | some w =>
    rw [e] at dec
    have hf := (CodeAt.fetch_at hc k w e s here).trans dec
    exact .step hf exec (.refl _)

theorem prologueAt {p : Word} (site : CodeAt image p prologueCode)
    (pc : s.pc = p) (valid : accessValid (s.getReg .x12) 8 = true) :
    Steps image s 4 4 (prEnd s) := by
  have hc : CodeAt image s.pc prologueCode := pc.symm ▸ site
  have a : Steps image s 1 1 (pr1 s) := by
    refine step hc 0 (.LD .x15 .x12 0) (by simp) rfl ?_
    apply if_pos
    change accessValid (s.getReg .x12 + signExtend12 0) 8 = true
    rw [se0, add_zero]; exact valid
  have b : Steps image (pr1 s) 1 1 (pr2 s) := step hc 1 (.ADDI .x16 .x11 0) rfl rfl rfl
  have c : Steps image (pr2 s) 1 1 (pr3 s) :=
    step hc 2 (.ADDI .x17 .x0 0) (by change s.pc + 4 + 4 = _; rw [BitVec.add_assoc]; rfl) rfl rfl
  have e : Steps image (pr3 s) 1 1 (prEnd s) :=
    step hc 3 (.ADDI .x26 .x0 0) (by change s.pc + 4 + 4 + 4 = _; simp only [BitVec.add_assoc]; rfl) rfl rfl
  exact ((a.trans b).trans c).trans e

theorem prologue (pc : s.pc = 5936) (valid : accessValid (s.getReg .x12) 8 = true) :
    Steps image s 4 4 (prEnd s) :=
  prologueAt prologue_at pc valid

private theorem nine {p : Word} (site : CodeAt image p loopCode)
    (pc : s.pc = p) (valid : accessValid (s.getReg .x16) 4 = true) :
    Steps image s 9 15 (brStep (bodyEnd s)) := by
  have a : Steps image s 1 1 (t1 s) := by
    refine step site 0 (.LWU .x18 .x16 0) (by simp [pc]) rfl ?_
    apply if_pos
    change accessValid (s.getReg .x16 + signExtend12 0) 4 = true
    rw [se0, add_zero]; exact valid
  have b : Steps image (t1 s) 1 1 (t2 s) :=
    step site 1 (.SLLI .x17 .x17 32) (by change s.pc + 4 = _; rw [pc]; rfl) rfl rfl
  have c : Steps image (t2 s) 1 1 (t3 s) :=
    step site 2 (.OR .x17 .x17 .x18)
      (by change s.pc + 4 + 4 = _; simp only [pc, BitVec.add_assoc]; rfl) rfl rfl
  have e : Steps image (t3 s) 1 4 (t4 s) :=
    step site 3 (.DIVU .x18 .x17 .x15)
      (by change s.pc + 4 + 4 + 4 = _; simp only [pc, BitVec.add_assoc]; rfl) rfl rfl
  have f : Steps image (t4 s) 1 4 (t5 s) :=
    step site 4 (.REMU .x17 .x17 .x15)
      (by change s.pc + 4 + 4 + 4 + 4 = _; simp only [pc, BitVec.add_assoc]; rfl) rfl rfl
  have g : Steps image (t5 s) 1 1 (t6 s) := by
    refine step site 5 (.SW .x16 .x18 0)
      (by change s.pc + 4 + 4 + 4 + 4 + 4 = _; simp only [pc, BitVec.add_assoc]; rfl) rfl ?_
    apply if_pos
    change accessValid (s.getReg .x16 + signExtend12 0) 4 = true
    rw [se0, add_zero]; exact valid
  have h : Steps image (t6 s) 1 1 (t7 s) :=
    step site 6 (.OR .x26 .x26 .x18)
      (by change s.pc + 4 + 4 + 4 + 4 + 4 + 4 = _; simp only [pc, BitVec.add_assoc]; rfl) rfl rfl
  have j : Steps image (t7 s) 1 1 (bodyEnd s) :=
    step site 7 (.ADDI .x16 .x16 0xffc)
      (by change s.pc + 4 + 4 + 4 + 4 + 4 + 4 + 4 = _; simp only [pc, BitVec.add_assoc]; rfl) rfl rfl
  have k : Steps image (bodyEnd s) 1 1 (brStep (bodyEnd s)) :=
    step site 8 (.BGEU .x16 .x31 0x1fe0) (by rw [bodyEnd_pc, pc]) rfl rfl
  exact (((((((a.trans b).trans c).trans e).trans f).trans g).trans h).trans j).trans k

/-- No doubleword outside the scratch area is written. -/
def Frame (s t : MachineState) : Prop :=
  ∀ p : Word, p.toNat < 0x6000 ∨ 0x60cc ≤ p.toNat → t.getMem p = s.getMem p

private theorem one_frame (x16 : s.getReg .x16 = addrOf 0x6000 m) (hm : m ≤ 50) :
    Frame s (brStep (bodyEnd s)) := by
  intro p hp
  have ne : p ≠ alignToDword (addrOf 0x6000 m) := by
    rintro rfl
    rw [alignToDword_toNat, addr_toNat _ _ (by omega)] at hp
    omega
  have changePC (t : MachineState) : (brStep t).getMem p = t.getMem p := by
    unfold brStep
    simp only [execInstrBr]; split_ifs <;> simp only [MachineState.getMem_setPC]
  have mem : (t5 s).getMem p = s.getMem p := by
    simp only [t5, t4, t3, t2, t1, execInstrBr, MachineState.getMem_setPC,
      MachineState.getMem_setReg]
  have cursor : (t5 s).getReg .x16 = addrOf 0x6000 m := by
    simp [t5, t4, t3, t2, t1, execInstrBr, MachineState.getReg_setReg_ne, x16]
  rw [changePC]
  simp only [bodyEnd, t7, t6, execInstrBr, MachineState.getMem_setPC,
    MachineState.getMem_setReg, se0, add_zero, cursor]
  rw [WordMem.setWord32_eq, MachineState.getMem_setMem_ne ne, mem]

private theorem timed {p : Word} (site : CodeAt image p loopCode)
    (hd : 0 < d) (bound : d ≤ 2^28) (hm : m ≤ 50) (hr : r < d)
    (pc : s.pc = p) (x15 : s.getReg .x15 = BitVec.ofNat 64 d)
    (x16 : s.getReg .x16 = addrOf 0x6000 m) (x17 : s.getReg .x17 = BitVec.ofNat 64 r)
    (x31 : s.getReg .x31 = addrOf 0x6000 0) :
    ∃ t, Steps image s (9*(m+1)) (15*(m+1)) t ∧ Frame s t := by
  induction m generalizing s r with
  | zero =>
    exact ⟨_, nine site pc (x16.symm ▸ span_valid 0 hm), one_frame x16 hm⟩
  | succ m ih =>
    have part := nine site pc (x16.symm ▸ span_valid (m+1) hm)
    obtain ⟨_, _, cursor, rem, _, _, keep, back, _⟩ :=
      loopIter site pc d 0x6000 (m+1) r hd bound hr (by decide) (by decide) (by omega)
        x15 x16 x17 x31 (span_valid _ hm)
    obtain ⟨u, run, mem⟩ := ih (s := brStep (bodyEnd s))
      (r := (divStep d 0x6000 s (m+1) r).2) (by omega)
      (by rw [divStep_snd]; exact Nat.mod_lt _ hd) (back (by omega))
      ((keep _ (by decide) (by decide) (by decide) (by decide)).trans x15)
      (cursor.trans (addr_pred _ _ (by omega))) rem
      ((keep _ (by decide) (by decide) (by decide) (by decide)).trans x31)
    exact ⟨u, (part.trans run).of_eq (by omega) (by omega),
      fun p hp => (mem p hp).trans (one_frame x16 hm p hp)⟩

private theorem unique {k c c' : Nat} (a : Steps image s k c t) (b : Steps image s k c' u) :
    t = u := by
  induction a generalizing c' u with
  | refl => cases b; rfl
  | step hf hs _ ih =>
    cases b with
    | step hf' hs' tail =>
      cases Option.some.inj (hf'.symm.trans hf)
      cases Option.some.inj (hs'.symm.trans hs)
      exact ih tail

theorem loopAt {p : Word} (site : CodeAt image p loopCode)
    (hd : 0 < d) (bound : d ≤ 2^28) (hm : m ≤ 50) (pc : s.pc = p)
    (x15 : s.getReg .x15 = BitVec.ofNat 64 d) (x16 : s.getReg .x16 = addrOf 0x6000 m)
    (x17 : s.getReg .x17 = 0) (x31 : s.getReg .x31 = addrOf 0x6000 0) :
    ∃ t, Steps image s (9*(m+1)) (15*(m+1)) t ∧ Frame s t ∧ t.pc = p + 36 ∧
      t.getReg .x16 = addrOf 0x6000 0 - 4 ∧
      t.getReg .x17 = BitVec.ofNat 64 (runDiv d 0x6000 s (m+1) 0).2 ∧
      t.getReg .x26 = s.getReg .x26 ||| orQ d 0x6000 s (m+1) 0 ∧
      WEq t (runDiv d 0x6000 s (m+1) 0).1 ∧ RegsPreserved [.x16,.x17,.x18,.x26] s t := by
  obtain ⟨_, t, steps, next, cur, rem, bits, words, keep⟩ :=
    loop_run site d 0x6000 hd bound (by decide) (by decide) m s 0 pc hd (by omega)
      x15 x16 x17 x31 (fun j hj => span_valid j (hj.trans hm))
  obtain ⟨u, run, mem⟩ := timed site hd bound hm hd pc x15 x16 x17 x31
  cases unique steps run
  refine ⟨t, run, mem, next, cur, rem, bits, words, ?_⟩
  intro i hi
  simp at hi
  exact keep i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2

theorem loop (hd : 0 < d) (bound : d ≤ 2^28) (hm : m ≤ 50) (pc : s.pc = 5952)
    (x15 : s.getReg .x15 = BitVec.ofNat 64 d) (x16 : s.getReg .x16 = addrOf 0x6000 m)
    (x17 : s.getReg .x17 = 0) (x31 : s.getReg .x31 = addrOf 0x6000 0) :
    ∃ t, Steps image s (9*(m+1)) (15*(m+1)) t ∧ Frame s t ∧ t.pc = 5988 ∧
      t.getReg .x16 = addrOf 0x6000 0 - 4 ∧
      t.getReg .x17 = BitVec.ofNat 64 (runDiv d 0x6000 s (m+1) 0).2 ∧
      t.getReg .x26 = s.getReg .x26 ||| orQ d 0x6000 s (m+1) 0 ∧
      WEq t (runDiv d 0x6000 s (m+1) 0).1 ∧ RegsPreserved [.x16,.x17,.x18,.x26] s t :=
  loopAt loop_at hd bound hm pc x15 x16 x17 x31

#print axioms prologue
#print axioms loop
end Alias29.U2752.Verifier.FirstDivide
