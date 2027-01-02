import VerifierPathFoldStep

/-! Iterate the reader at PC 11264, short-circuiting exactly at
the first failed split. No premise asserts that every split succeeds. -/
namespace Alias29.U2752.Verifier.PathFold
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Wire (pathMod)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {k : Fin 4}

/-- Both results refer to the same pure report. In particular the
reported counts include the successful prefix of a failed read. -/
structure Realizes (h : Hash) (s : MachineState) (sig : Wire.Sig2752 k)
    (i : Fin 36) (n : ℕ) (r : Report) : Prop where
  pass : ∀ y, r.node = some y →
    ∃ t, Parent.Complete s t sig i n ∧ t.getReg .x21 ++ t.getReg .x20 = y ∧
      Unary.Run h s t r.steps r.ordinary r.blocks
  fail : r.node = none → Halt h s r.steps r.ordinary r.blocks

variable {h : Hash} {s t : MachineState} {kind tree dir height : Word} {x : BitVec 128}
  {sig : Wire.Sig2752 k} {i : Fin 36} {n : ℕ} {r : Report} {v : BitVec 256}

theorem Realizes.denied (bad : Halt h s 46 91 0) : Realizes h s sig i n rejected :=
  ⟨by simp [rejected], fun _ => bad⟩

theorem Realizes.last (ready : Parent.Ready s sig i 1) (d : Parent.Done s t v)
    (run : Unary.Run h s t (edgeSteps (pathMod k i) dir) (edgeCost (pathMod k i) dir) 1) :
    Realizes h s sig i 1
      (Report.prepend ⟨some (PathMerge.parent v), 0, 0, 0⟩ (pathMod k i) dir) := by
  refine ⟨?_, by simp [Report.prepend]⟩
  intro y eq
  exact ⟨t, Parent.finish_one ready d, d.node.trans (Option.some.inj eq), run⟩

theorem Realizes.prepend (tail : Realizes h t sig (i+1) (n+1) r)
    (ready : Parent.Ready s sig i (n+2)) (d : Parent.Done s t v)
    (run : Unary.Run h s t (edgeSteps (pathMod k i) dir) (edgeCost (pathMod k i) dir) 1) :
    Realizes h s sig i (n+2) (r.prepend (pathMod k i) dir) := by
  refine ⟨?_, fun bad => (tail.fail bad).prepend run⟩
  intro y eq
  obtain ⟨u, c, node, path⟩ := tail.pass y eq
  exact ⟨u, Parent.prepend ready d c, node, run.trans path⟩

/-- A positive number of iterations is required by the machine's
do-while loop. Ready supplies the cursor, remaining slots and depth. -/
theorem loop (h : Hash) (pc : s.pc = 11264) (a : NodeAt s kind tree dir height x)
    (r : Parent.Ready s sig i (n+1)) :
    Realizes h s sig i (n+1) (eval h sig kind tree (n+1) i dir height x) := by
  induction n generalizing s i dir height x with
  | zero =>
    rw [eval]
    split
    · rename_i ok
      obtain ⟨t, d, run⟩ := merge h a r ok
      exact Realizes.last r d run
    · exact Realizes.denied (reject h pc a r ‹_›)
  | succ n ih =>
    rw [eval]
    split
    · rename_i ok
      obtain ⟨t, d, run⟩ := merge h a r ok
      obtain ⟨same, next⟩ := r.repeat d
      exact (ih (same.trans pc) (a.next d) next).prepend r d run
    · exact Realizes.denied (reject h pc a r ‹_›)

end Alias29.U2752.Verifier.PathFold
