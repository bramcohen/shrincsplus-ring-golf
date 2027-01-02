import VerifierPathFullLower

/-! The top path can reject during a repeating read, reject the
candidate at the final edge, or finish the three comparison queries. -/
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

structure Outcome (pk : PublicKey) (out : Report PublicKey) (r : Execution) : Prop where
  success : r.exit = .success ↔ out.value = some pk
  failure : r.exit = .failure ↔ out.value ≠ some pk
  status : r.state.getReg .x10 = if r.exit = .success then 0 else 1
  cycles : r.cycles = out.cycles
  compressions : r.compressions = out.blocks

private theorem Outcome.prepend {path : Report Node} {out : Report PublicKey}
    (run : Unary.Run h s t path.steps path.ordinary path.blocks) (fuel : ℕ)
    (last : Outcome pk out (evalWithAnswerFn h (Riscv.execute image (fuel + out.steps) t))) :
    Outcome pk (path.prepend out)
      (evalWithAnswerFn h (Riscv.execute image (fuel + (path.prepend out).steps) s)) := by
  rw [show fuel + (path.prepend out).steps = fuel + out.steps + path.steps by
    simp only [Report.prepend]; omega, run.execute]
  refine ⟨last.success, last.failure, last.status, ?_, ?_⟩
  · simp only [Execution.charge, last.cycles, Report.cycles, Report.prepend]
    omega
  · simp only [Execution.charge, last.compressions, Report.prepend]

private theorem cost (h : Hash) (sig : Wire.Sig2752 k) (m : Token) (pk : PublicKey)
    (dir : Word) (z : Node) :
    let out := compareKey h sig m pk dir z
    PathLast.terminalCost sig m z pk dir = ⟨out.steps, out.cycles, out.blocks, out.blocks⟩ := by
  dsimp only [PathLast.terminalCost, compareKey, Report.cycles]
  split <;> simp only
  · congr 1
    omega

private theorem Outcome.of_last {out : Report PublicKey} {accepts : Prop}
    {charge : ShrincsGolfCandidate.S2795.Machine.Base.ExecCost} {b c fuel : ℕ}
    (last : PathLast.Outcome pk accepts charge
      (evalWithAnswerFn h (Riscv.execute image (fuel + charge.steps) t)) b c)
    (eq : out.value = some pk ↔ accepts)
    (paid : charge = ⟨out.steps, out.cycles, out.blocks, out.blocks⟩) :
    Outcome pk out (evalWithAnswerFn h (Riscv.execute image (fuel + out.steps) t)) := by
  cases paid
  exact ⟨last.success.trans eq.symm, last.failure.trans (not_congr eq.symm),
    last.status, last.cycles, last.compressions⟩

private theorem Reached.terminal {dir : Word} {z : Node} (c : Reached s t sig 3 z dir)
    (field : Last.wide (s.getMem 12608) (s.getMem 12616) = sig.top.val)
    (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk)
    (h : Hash) (fuel : ℕ) :
    let out := compareKey h sig m pk dir z
    Outcome pk out (evalWithAnswerFn h (Riscv.execute image (fuel + out.steps) t)) := by
  obtain ⟨u, reader, done⟩ := c.via
  have last := done.terminal (m := m)
    (by rw [reader.mem 12608 (by decide), reader.mem 12616 (by decide), field])
    (by rw [reader.mem 4384 (by decide), mark])
    (key.keep (reader.mem 32 (by decide)) (reader.mem 40 (by decide))) h fuel
  exact Outcome.of_last (out := compareKey h sig m pk dir z) (fuel := fuel) last
    (compare_iff h sig m pk dir z) (cost h sig m pk dir z)

private theorem finish_terminal {dir : Word} (path : Report Node)
    (trace : (∀ z, path.value = some z → ∃ t, Reached s t sig 3 z dir ∧
      Unary.Run h s t path.steps path.ordinary path.blocks) ∧
      (path.value = none → PathFold.Halt h s path.steps path.ordinary path.blocks))
    (field : Last.wide (s.getMem 12608) (s.getMem 12616) = sig.top.val)
    (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk) (fuel : ℕ) :
    let out := path.finish (compareKey h sig m pk dir)
    Outcome pk out (evalWithAnswerFn h (Riscv.execute image (fuel + out.steps) s)) := by
  dsimp only
  cases e : path.value with
  | none =>
    rw [Report.stop e]
    obtain ⟨v, _, status, halt⟩ := (trace.2 e).execute
    dsimp only
    rw [halt]
    exact ⟨by simp, by simp, status, rfl, rfl⟩
  | some z =>
    rw [Report.next e]
    obtain ⟨t, done, run⟩ := trace.1 z e
    exact Outcome.prepend (path := path) (out := compareKey h sig m pk dir z)
      run fuel (done.terminal field mark key h fuel)

/-- Every input at HT3 reaches an exit. Extra fuel can be zero. The
field, token and public key are read in the original tree-entry state. -/
theorem terminal (r : PathBudget.Tree s sig 3) (a : TreeHead.Inputs s lf tree x y)
    (field : Last.wide (s.getMem 12608) (s.getMem 12616) = sig.top.val)
    (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk)
    (h : Hash) (fuel : ℕ) :
    let out := top h sig lf tree x y m pk
    Outcome pk out (evalWithAnswerFn h (Riscv.execute image (fuel + out.steps) s)) := by
  exact finish_terminal (climb h sig 3 lf tree x y) (climb_run r a h) field mark key fuel

end Alias29.U2752.Verifier.PathFull
