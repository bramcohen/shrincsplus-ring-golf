import VerifierPositionBoxes

/-! The three unsigned threshold comparisons. Account for all branches
and jumps on the way to the common entry of the ring digit code. -/
namespace Alias29.U2752.Verifier.Locate
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 600000

/-- The two bits indexing the path moduli. -/
def profile (n : ℕ) :=
  if n < 223142400 then 0 else if n < 231329280 then 1 else if n < 310049280 then 2 else 3

theorem profile_bits {n : ℕ} (bound : n < 312698880) :
    let p := point n
    profile n = (if p.1 < 960 then 0 else 1) + (if p.2.1 < 312 then 0 else 2) := by
  dsimp only [point, profile]
  split_ifs <;> (try dsimp only at *) <;> omega

/-- Number of instructions from the first threshold load at 4492. -/
def chooseSteps (n : ℕ) :=
  if n < 223142400 then 14 else if n < 231329280 then 19 else if n < 310049280 then 23 else 24

private structure Probe (s t : MachineState) (n : ℕ) (bound : ℕ) (hit miss : Word) : Prop where
  run : Steps image s 3 3 t
  pc : t.pc = if n < bound then hit else miss
  regs : RegsPreserved [.x8] s t
  mem : ∀ p, t.getMem p = s.getMem p

variable {s t u : MachineState} {n b x y k : ℕ} {hit miss : Word}

private theorem Probe.prepend (q : Probe s t n b hit miss) (h : Box t u x y k) :
    Box s u x y k := by
  refine ⟨h.pc, h.col, h.row, q.regs.trans h.regs (by simp [scratch]) (fun _ h => h), ?_⟩
  intro p
  rw [h.mem, q.mem]

private theorem probe0 (pc : s.pc = 4492) (idx : (s.getReg .x9).toNat = n) :
    Probe s (check0.res.toState s) n 223142400 4684 4504 := by
  refine ⟨symRun_sound check0 (partAt 31 3 (by decide)) s pc trivial, ?_,
    SymState.regsPreserved (st := check0.res.st) (by decide) s _,
    SymState.memEq_of_nil (st := check0.res.st) rfl s _⟩
  simp only [Result.toState_pc, check0.res, E.eval, CmpOp.eval, BitVec.ult,
    decide_eq_true_eq, idx]
  rfl

private theorem probe1 (pc : s.pc = 4504) (idx : (s.getReg .x9).toNat = n) :
    Probe s (check1.res.toState s) n 231329280 4632 4516 := by
  refine ⟨symRun_sound check1 (partAt 34 3 (by decide)) s pc trivial, ?_,
    SymState.regsPreserved (st := check1.res.st) (by decide) s _,
    SymState.memEq_of_nil (st := check1.res.st) rfl s _⟩
  simp only [Result.toState_pc, check1.res, E.eval, CmpOp.eval, BitVec.ult,
    decide_eq_true_eq, idx]
  rfl

private theorem probe2 (pc : s.pc = 4516) (idx : (s.getReg .x9).toNat = n) :
    Probe s (check2.res.toState s) n 310049280 4580 4528 := by
  refine ⟨symRun_sound check2 (partAt 37 3 (by decide)) s pc trivial, ?_,
    SymState.regsPreserved (st := check2.res.st) (by decide) s _,
    SymState.memEq_of_nil (st := check2.res.st) rfl s _⟩
  simp only [Result.toState_pc, check2.res, E.eval, CmpOp.eval, BitVec.ult,
    decide_eq_true_eq, idx]
  rfl

theorem select (pc : s.pc = 4492) (base : s.getReg .x5 = 4096)
    (idx : (s.getReg .x9).toNat = n) (hi : n < 312698880) :
    ∃ t, Steps image s (chooseSteps n) (chooseSteps n + 9) t ∧
      Box s t (point n).1 (point n).2.1 (profile n) := by
  have a := probe0 pc idx
  by_cases ha : n < 223142400
  · obtain ⟨t, r, h⟩ := first (a.pc.trans (if_pos ha)) base idx hi
    simp only [chooseSteps, profile, point, if_pos ha]
    exact ⟨t, a.run.trans r, a.prepend h⟩
  have c := probe1 (a.pc.trans (if_neg ha)) (n := n) idx
  by_cases hc : n < 231329280
  · obtain ⟨t, r, h⟩ := right (c.pc.trans (if_pos hc)) base idx (by omega) hi
    simp only [chooseSteps, profile, point, if_neg ha, if_pos hc]
    exact ⟨t, (a.run.trans c.run).trans r, a.prepend (c.prepend h)⟩
  have d := probe2 (c.pc.trans (if_neg hc)) (n := n) idx
  by_cases hd : n < 310049280
  · obtain ⟨t, r, h⟩ := below (d.pc.trans (if_pos hd)) base idx (by omega) hi
    simp only [chooseSteps, profile, point, if_neg ha, if_neg hc, if_pos hd]
    exact ⟨t, ((a.run.trans c.run).trans d.run).trans r, a.prepend (c.prepend (d.prepend h))⟩
  · obtain ⟨t, r, h⟩ := last (d.pc.trans (if_neg hd)) base idx (by omega) hi
    simp only [chooseSteps, profile, point, if_neg ha, if_neg hc, if_neg hd]
    exact ⟨t, ((a.run.trans c.run).trans d.run).trans r, a.prepend (c.prepend (d.prepend h))⟩

end Alias29.U2752.Verifier.Locate
