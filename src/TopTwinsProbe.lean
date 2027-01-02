import TopTwinsCode

/-! Compare the next complete entry and return to the loop or flag
both matching entries. The comparison includes the high digit. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

variable {s t u : MachineState} {im : Image} {base : Word} {n : Nat}

def Twin (s : MachineState) (p : Word) : Prop :=
  s.getMem p = s.getReg .x13 ∧ s.getMem (p+8) = s.getReg .x15

structure Read (s t : MachineState) : Prop where
  regs : RegsPreserved [.x19] s t
  mem : ∀ p, t.getMem p = s.getMem p

theorem Read.trans (a : Read s t) (b : Read t u) : Read s u :=
  ⟨fun r hr => (b.regs r hr).trans (a.regs r hr), fun p => (b.mem p).trans (a.mem p)⟩

theorem Read.ready (a : Read s t) (h : Ready s n) : Ready t n := by
  constructor <;> simp only [a.regs .x16 (by decide), a.regs .x8 (by decide)]
  exacts [h.aligned, h.entries, h.room]

theorem Ready.probe_shared (h : Ready s (n+1)) (block : ScanAt im base) (pc : s.pc = base) :
    ∃ t k, Steps im s k k t ∧ Read s t ∧
      ((k ≤ 5 ∧ ¬ Twin s (s.getReg .x16) ∧ t.pc = base+36) ∨
       (k = 5 ∧ Twin s (s.getReg .x16) ∧ t.pc = base+20)) := by
  have testRun := testSteps_shared block pc
  rw [if_neg h.ne] at testRun
  let a := test.res.st.toState s (base+4)
  have aRead : Read s a := ⟨SymState.regsPreserved rfl s _, fun _ => rfl⟩
  have lo := (aRead.ready h).lowSteps_shared block rfl
  rw [aRead.mem, aRead.regs .x16 (by decide), aRead.regs .x13 (by decide)] at lo
  by_cases l : s.getMem (s.getReg .x16) ≠ s.getReg .x13
  · rw [if_pos l] at lo
    exact ⟨_, 3, testRun.trans lo,
      aRead.trans ⟨SymState.regsPreserved rfl a _, fun _ => rfl⟩,
      .inl ⟨by decide, fun d => l d.1, rfl⟩⟩
  rw [if_neg l] at lo
  let b := low.res.st.toState a (base+12)
  have bRead : Read s b := aRead.trans ⟨SymState.regsPreserved rfl a _, fun _ => rfl⟩
  have hi := (bRead.ready h).highSteps_shared block rfl
  rw [bRead.mem, bRead.regs .x16 (by decide), bRead.regs .x15 (by decide)] at hi
  by_cases r : s.getMem (s.getReg .x16 + 8) ≠ s.getReg .x15
  · rw [if_pos r] at hi
    exact ⟨_, 5, (testRun.trans lo).trans hi,
      bRead.trans ⟨SymState.regsPreserved rfl b _, fun _ => rfl⟩,
      .inl ⟨by decide, fun d => r d.2, rfl⟩⟩
  rw [if_neg r] at hi
  exact ⟨_, 5, (testRun.trans lo).trans hi,
    bRead.trans ⟨SymState.regsPreserved rfl b _, fun _ => rfl⟩,
    .inr ⟨rfl, ⟨not_ne_iff.mp l, not_ne_iff.mp r⟩, rfl⟩⟩

theorem Ready.probe (h : Ready s (n+1)) (block : CodeAt im base code) (pc : s.pc = base) :
    ∃ t k, Steps im s k k t ∧ Read s t ∧
      ((k ≤ 5 ∧ ¬ Twin s (s.getReg .x16) ∧ t.pc = base+36) ∨
       (k = 5 ∧ Twin s (s.getReg .x16) ∧ t.pc = base+20)) :=
  h.probe_shared (scanAt block) pc

def flag (w : Word) : Word := replaceWord32 w 1 1

theorem flag_halves (w : Word) :
    extractWord32 (flag w) 0 = extractWord32 w 0 ∧ extractWord32 (flag w) 1 = 1 :=
  ⟨(WordMem.extractWord32_replaceWord32_other _ _).2,
    (WordMem.extractWord32_replaceWord32_same _ _).2⟩

def Marked (s t : MachineState) (p : Word) : Prop :=
  t.getReg .x26 = 1 ∧ ∀ a, t.getMem a =
    if a = s.getReg .x8 + 24 then flag (s.getMem (s.getReg .x8 + 24))
    else if a = p + 24 then flag (s.getMem (p+24))
    else s.getMem a

theorem Read.marked (a : Read s t) (pc : Word) :
    Marked s (mark.res.st.toState t pc) (s.getReg .x16) := by
  refine ⟨rfl, ?_⟩
  intro p
  simp only [SymState.toState_getMem, mark.res, memEval_cons, memEval_nil,
    Addr.eval, E.eval, BinOp.eval, a.regs .x8 (by decide), a.regs .x16 (by decide), a.mem]
  rfl

structure Next (s t : MachineState) : Prop where
  regs : RegsPreserved [.x16,.x19] s t
  mem : ∀ p, t.getMem p = s.getMem p
  cur : t.getReg .x16 = s.getReg .x16 + 32

theorem Next.ready (a : Next s t) (h : Ready s (n+1)) : Ready t n := by
  obtain ⟨al, eq, b⟩ := h
  have small : MEMORY_BYTES < 2^64 := by decide
  have d : (32 : Word).toNat = 32 := rfl
  have cursor : (t.getReg .x16).toNat = (s.getReg .x16).toNat + 32 := by
    rw [a.cur, BitVec.toNat_add_of_lt (by omega)]
    rfl
  constructor <;> simp only [cursor, a.regs .x8 (by decide)] <;> omega

theorem Ready.step_shared (h : Ready s (n+1)) (block : ScanAt im base) (pc : s.pc = base) :
    ∃ t k, Steps im s k k t ∧
      ((k ≤ 7 ∧ ¬ Twin s (s.getReg .x16) ∧ t.pc = base ∧ Next s t) ∨
       (k = 9 ∧ Twin s (s.getReg .x16) ∧ t.pc = base+44 ∧
        RegsPreserved [.x16,.x19,.x26] s t ∧ Marked s t (s.getReg .x16))) := by
  obtain ⟨u,k,run,a,(⟨bound,miss,p⟩ | ⟨hitCost,hit,p⟩)⟩ := h.probe_shared block pc
  · have tailRun := olderSteps_shared block p
    have regs : RegsPreserved [.x16,.x19] u (older.res.st.toState u base) :=
      SymState.regsPreserved rfl u _
    refine ⟨_,_,run.trans tailRun,.inl ⟨by omega,miss,rfl,?_,a.mem,?_⟩⟩
    · exact a.regs.trans regs (by simp) (by simp)
    · rw [← a.regs .x16 (by decide)]
      rfl
  · have tailRun := (a.ready h).markSteps_shared block p
    have regs : RegsPreserved [.x16,.x19,.x26] u (mark.res.st.toState u (base+44)) :=
      SymState.regsPreserved rfl u _
    exact ⟨_,_,run.trans tailRun,.inr ⟨by omega, hit, rfl,
      a.regs.trans regs (by simp) (by simp), a.marked _⟩⟩

theorem Ready.step (h : Ready s (n+1)) (block : CodeAt im base code) (pc : s.pc = base) :
    ∃ t k, Steps im s k k t ∧
      ((k ≤ 7 ∧ ¬ Twin s (s.getReg .x16) ∧ t.pc = base ∧ Next s t) ∨
       (k = 9 ∧ Twin s (s.getReg .x16) ∧ t.pc = base+44 ∧
        RegsPreserved [.x16,.x19,.x26] s t ∧ Marked s t (s.getReg .x16))) :=
  h.step_shared (scanAt block) pc

end Alias29.U2752.TopTwins
