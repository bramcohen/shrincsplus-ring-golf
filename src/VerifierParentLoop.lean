import VerifierParentRecords
import VerifierParentStep

/-! Iterate the repeating edges until the exclusive bound. The
direction bits and wire moduli determine the ordinary cycle budget
even though the actual parent values depend on the HASH answers. -/
namespace Alias29.U2752.Verifier.Parent
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Wire (pathMod)
set_option autoImplicit false

variable {k : Fin 4} {sig : Wire.Sig2752 k} {s t u : MachineState}
  {i : Fin 36} {n : ℕ} {a : BitVec 256}

def budget (k : Fin 4) (i : Fin 36) (dir : Word) : ℕ → ℕ
  | 0 => 0
  | n+1 => Sibling.cycles (pathMod k i) + Order.cost dir + 40 +
      budget k (i+1) (dir >>> 1) n

theorem budget_le (k : Fin 4) (i : Fin 36) (dir : Word) (n : ℕ) :
    budget k i dir n ≤ 140*n := by
  induction n generalizing i dir with
  | zero => simp [budget]
  | succ n ih =>
    rw [budget, Nat.mul_succ, Nat.add_comm _ 140]
    apply Nat.add_le_add _ (ih _ _)
    unfold Sibling.cycles Order.cost
    split_ifs <;> decide

structure Complete (s t : MachineState) (sig : Wire.Sig2752 k) (i : Fin 36) (n : ℕ) : Prop
    extends Frame s t where
  pc : t.pc = s.pc + 432
  tab : Loaded t sig
  ptr : t.getReg .x24 = Combine.slot 0x5000 (i.val + n)
  height : t.getReg .x28 = t.getReg .x25
  index : t.getReg .x22 = s.getReg .x22 >>> n
  last : ∃ a, t.getReg .x21 ++ t.getReg .x20 = PathMerge.parent a
  bound : Sibling.current t < 131 * 2^120

theorem finish_one (r : Ready s sig i 1) (d : Done s t a) : Complete s t sig i 1 := by
  refine ⟨d.toFrame, ?_, r.tab.keep d.toFrame, d.cursor r.ptr, ?_, d.index, ⟨a, d.node⟩, d.bound⟩
  · rw [r.branch d, if_pos rfl]
  · exact BitVec.eq_of_toNat_eq (r.depth_after d)

theorem prepend (r : Ready s sig i (n+2)) (d : Done s t a)
    (endState : Complete t u sig (i+1) (n+1)) : Complete s u sig i (n+2) := by
  refine ⟨d.toFrame.trans endState.toFrame, ?_, endState.tab, ?_, endState.height, ?_,
    endState.last, endState.bound⟩
  · rw [endState.pc, (r.repeat d).1]
  · rw [endState.ptr, successor r.room, Nat.add_assoc, Nat.add_comm 1]
  · rw [endState.index, d.index, ← BitVec.shiftRight_add, Nat.add_comm 1]

/-- The reader is the head of a do-while loop, so at least one record
must remain. The bound includes every rejection and every fuel cutoff. -/
theorem Ready.loop (r : Ready s sig i (n+1)) :
    Segment image (fun t => Complete s t sig i (n+1)) s (n+1)
      (budget k i (s.getReg .x22) (n+1)) := by
  induction n generalizing s i with
  | zero =>
    rw [budget, budget]
    refine (segment r.site r.entry).bind (b' := 0) (o' := 0) ?_
    rintro _ ⟨_, d⟩
    exact .next (finish_one r d)
  | succ n ih =>
    rw [budget]
    have head := segment r.site r.entry
    refine (head.bind (b' := n+1) (o' := budget k (i+1) (s.getReg .x22 >>> 1) (n+1))
      ?_).weaken (by omega) le_rfl
    rintro t ⟨_, d⟩
    have tail := ih (r.repeat d).2
    rw [d.index] at tail
    exact tail.bind (b' := 0) (o' := 0) (fun _ u => .next (prepend r d u))

end Alias29.U2752.Verifier.Parent
