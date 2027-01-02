import VerifierPathFullModel

/-! The first parent and the repeating climb, then a final sibling
read on HT0, HT1 and HT2. Both possible rejections include HALT. -/
namespace Alias29.U2752.Verifier.PathFull
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.Startup (Node)
open Keygen.RootPackets (Pair)
open Uniform2752.Digest (Token)
open PathBudget (leafIndex treeKind shallow repeats start treeOrdinary treeBlocks)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {k l : Fin 4} {i : Fin 3} {sig : Wire.Sig2752 k}
  {lf tree : Word} {x y : Node} {m : Token} {pk : PublicKey}
variable {s t : MachineState} {h : Hash}

/-- The completed climb includes the frame from tree entry, before
the first HASH packet was written. -/
structure Reached (s t : MachineState) (sig : Wire.Sig2752 k) (l : Fin 4)
    (z : Node) (dir : Word) : Prop where
  via : ∃ u, PathBudget.AtReader s u sig l ∧ PathLast.Climb u t sig l z dir
  mem : ∀ q : Word, q.toNat < 4096 ∨ 4192 ≤ q.toNat → t.getMem q = s.getMem q

theorem climb_run (r : PathBudget.Tree s sig l) (a : TreeHead.Inputs s lf tree x y) (h : Hash) :
    let out := climb h sig l lf tree x y
    (∀ z, out.value = some z → ∃ t, Reached s t sig l z (direction k l lf) ∧
      Unary.Run h s t out.steps out.ordinary out.blocks) ∧
    (out.value = none → PathFold.Halt h s out.steps out.ordinary out.blocks) := by
  obtain ⟨u, d, first⟩ := TreeHead.run r a h
  have folded := PathFold.run h d.toAtReader
    ⟨d.kind, d.position, d.index, d.height, d.node⟩
  refine ⟨?_, fun bad => (folded.2 bad).prepend first⟩
  intro z good
  obtain ⟨t, done, path⟩ := folded.1 z good
  exact ⟨t, ⟨⟨u, d.toAtReader, done.complete, d.pc, d.layer,
    done.output.node, done.output.dir⟩, done.mem⟩, first.trans path⟩

/-- The reader in Draw is existential. The ordered children,
cursor and preserved words are facts about the actual draw state. -/
structure Next (s t : MachineState) (sig : Wire.Sig2752 k) (i : Fin 3) (p : Pair) : Prop
    extends Order.PairAt t p where
  draw : ∃ u, PathBudget.Draw sig i.succ u t
  pc : t.pc = 8188
  bound : p.1.toNat < 131 * 2^120 ∧ p.2.toNat < 131 * 2^120
  mem : ∀ q : Word, q.toNat < 4096 ∨ 4192 ≤ q.toNat → t.getMem q = s.getMem q

theorem Next.cursor {p : Pair} (n : Next s t sig i p) :
    t.getReg .x24 = PathBudget.cursor k i.succ.succ ∧ Parent.Loaded t sig := by
  obtain ⟨_, d⟩ := n.draw
  exact d.cursor_eq

private theorem next {u v : MachineState} {z : Node} {dir : Word}
    (n : PathLast.Next u t v sig i z dir)
    (frame : ∀ q : Word, q.toNat < 4096 ∨ 4192 ≤ q.toNat → t.getMem q = s.getMem q) :
    Next s v sig i (PathLast.children sig i z dir) := by
  refine ⟨n.toPairAt, ⟨u, n.draw⟩, n.pc, ?_, fun q hq => (n.mem q).trans (frame q hq)⟩
  unfold PathLast.children Last.ordered
  have small : (BitVec.ofNat 128 (PathLast.sibling sig i z)).toNat < 131 * 2^120 := by
    rw [BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) n.bound.2
  split
  · exact ⟨n.bound.1, small⟩
  · exact ⟨small, n.bound.1⟩

structure Rejected (h : Hash) (s : MachineState) (out : Report Pair) : Prop where
  execute : ∃ t, (t.pc = 11444 ∨ t.pc = 11884) ∧ t.getReg .x10 = 1 ∧
    ∀ fuel, evalWithAnswerFn h (Riscv.execute image (fuel + out.steps) s) =
      ⟨.failure, t, out.cycles, out.blocks⟩

/-- For every first leaf pair, continue with exactly the reported
pair or execute the rejecting ECALL with any amount of extra fuel. -/
theorem lower_run (r : PathBudget.Tree s sig i.castSucc)
    (a : TreeHead.Inputs s lf tree x y) (h : Hash) :
    let out := lower h sig i lf tree x y
    (∀ p, out.value = some p → ∃ t, Next s t sig i p ∧
      Unary.Run h s t out.steps out.ordinary out.blocks) ∧
    (out.value = none → Rejected h s out) := by
  have trace := climb_run r a h
  dsimp only [lower]
  dsimp only at trace
  generalize climb h sig i.castSucc lf tree x y = path at trace ⊢
  cases e : path.value with
  | none =>
    rw [Report.stop e]
    obtain ⟨u, pc, status, halt⟩ := (trace.2 e).execute
    exact ⟨by simp, fun _ => ⟨u, .inl pc, status, halt⟩⟩
  | some z =>
    rw [Report.next e]
    obtain ⟨t, ⟨⟨u, reader, c⟩, frame⟩, run⟩ := trace.1 z e
    unfold handoff
    split
    · rename_i ok
      obtain ⟨v, tail, n⟩ := c.next_draw reader.control ok
      refine ⟨?_, by simp [Report.prepend]⟩
      intro p eq
      obtain rfl := Option.some.inj eq
      exact ⟨v, next n frame, run.trans (.steps h tail)⟩
    · rename_i bad
      obtain ⟨v, pc, status, _, halt⟩ := c.reject (not_lt.mp bad)
      refine ⟨by simp [Report.prepend], fun _ => ⟨v, .inr pc, status, ?_⟩⟩
      intro fuel
      dsimp only [Report.prepend, Report.cycles]
      rw [Nat.add_comm _ 48, ← Nat.add_assoc, run.execute, halt, evalWithAnswerFn_pure]
      simp only [Execution.charge, Nat.add_zero]
      congr 1
      omega

end Alias29.U2752.Verifier.PathFull
