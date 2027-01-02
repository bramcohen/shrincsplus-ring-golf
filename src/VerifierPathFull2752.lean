import VerifierPathFullLower

namespace Alias29.U2752.Verifier.PathFull
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.Startup (Node)
open Keygen.RootPackets (Pair)
open Uniform2752.Digest (Token)
open PathBudget (leafIndex treeKind shallow repeats start treeOrdinary treeBlocks)
set_option autoImplicit false

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

section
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
end

variable {k l : Fin 4} {i : Fin 3} {sig : Wire.Sig2752 k}
  {lf tree : Word} {x y : Node} {m : Token} {pk : PublicKey}

structure Fits {α : Type} (r : Report α) (n c b : ℕ) : Prop where
  steps : r.steps ≤ n
  ordinary : r.ordinary ≤ c
  blocks : r.blocks ≤ b
  full : r.value ≠ none → r.blocks = b

abbrev Limits {α : Type} (k l : Fin 4) (r : Report α) :=
  Fits r 2500 (treeOrdinary k l) (treeBlocks k l)

private theorem Fits.finish {α β : Type} {r : Report α} {f : α → Report β}
    {n c b m d a : ℕ} (p : Fits r n c b) (q : ∀ z, Fits (f z) m d a) :
    Fits (r.finish f) (n+m) (c+d) (b+a) := by
  cases e : r.value with
  | none =>
    rw [Report.stop e]
    exact ⟨p.steps.trans (Nat.le_add_right _ _), p.ordinary.trans (Nat.le_add_right _ _),
      p.blocks.trans (Nat.le_add_right _ _), fun bad => False.elim (bad rfl)⟩
  | some z =>
    rw [Report.next e]
    exact ⟨Nat.add_le_add p.steps (q z).steps, Nat.add_le_add p.ordinary (q z).ordinary,
      Nat.add_le_add p.blocks (q z).blocks,
      fun ok => congrArg₂ Nat.add (p.full (e ▸ Option.some_ne_none z)) ((q z).full ok)⟩

private def through (k l : Fin 4) :=
  PathBudget.setupCost k l + 48 + PathBudget.bound k (start k l.succ) (repeats k l.succ)

private theorem climb_limits (h : Hash) (sig : Wire.Sig2752 k) (l : Fin 4)
    (lf tree : Word) (x y : Node) :
    Fits (climb h sig l lf tree x y) 804 (through k l) (1 + repeats k l.succ) := by
  let dir := leafIndex l lf >>> (1 : ℕ)
  let ht := BitVec.ofNat 64 (shallow k l + 1)
  let z := TreeHead.result h k l lf tree x y
  have first := TreeHead.costs k l lf
  have loop := PathFold.limits h sig l (treeKind l) tree dir ht z
  have exactCost := PathFold.bound h sig (treeKind l) tree (repeats k l.succ)
    (start k l.succ) dir ht z
  refine ⟨Nat.le_trans (Nat.add_le_add (Nat.le_refl _) loop.1) ?_,
    Nat.add_le_add first.2.2 loop.2.2.2, Nat.add_le_add_left loop.2.2.1 1,
    fun ok => congrArg (1 + ·) (exactCost.pass ok).2.2⟩
  have range : ∀ k l : Fin 4, shallow k l ≤ 1 ∧ repeats k l.succ ≤ 8 := by decide +kernel
  have := range k l
  have jump : TreeHead.jump lf ≤ 1 := by unfold TreeHead.jump; split <;> decide
  omega

private theorem handoff_limits (sig : Wire.Sig2752 k) (i : Fin 3) (dir : Word) (z : Node) :
    Fits (handoff sig i dir z) 61 106 0 := by
  unfold handoff
  split <;> exact ⟨by dsimp; omega, by dsimp; omega, le_rfl, fun _ => rfl⟩

private theorem compare_limits (h : Hash) (sig : Wire.Sig2752 k) (m : Token) (pk : PublicKey)
    (dir : Word) (z : Node) :
    Fits (compareKey h sig m pk dir z) 147 201 3 := by
  unfold compareKey
  split
  · exact ⟨by dsimp; omega, by dsimp; omega, le_rfl, fun _ => rfl⟩
  · exact ⟨by decide, by decide, by decide, fun bad => False.elim (bad rfl)⟩

private theorem schedule : ∀ (k : Fin 4) (i : Fin 3),
    treeOrdinary k i.castSucc = through k i.castSucc + 106 ∧
    treeBlocks k i.castSucc = 1 + repeats k i.castSucc.succ + 0 := by decide +kernel

theorem lower_limits (h : Hash) (sig : Wire.Sig2752 k) (i : Fin 3)
    (lf tree : Word) (x y : Node) : Limits k i.castSucc (lower h sig i lf tree x y) := by
  have b := (climb_limits h sig i.castSucc lf tree x y).finish
    (handoff_limits sig i (direction k i.castSucc lf))
  unfold Limits
  rw [(schedule k i).1, (schedule k i).2]
  exact ⟨b.steps.trans (by decide), b.ordinary, b.blocks, b.full⟩

theorem top_limits (h : Hash) (sig : Wire.Sig2752 k) (lf tree : Word) (x y : Node) (m : Token)
    (pk : PublicKey) : Limits k 3 (top h sig lf tree x y m pk) := by
  have b := (climb_limits h sig 3 lf tree x y).finish (compare_limits h sig m pk (direction k 3 lf))
  have sum : treeOrdinary k 3 = through k 3 + 201 := by
    change PathBudget.setupCost k 3 + 48 + (_ + 201) = _
    rw [← Nat.add_assoc]
    rfl
  unfold Limits
  rw [sum]
  exact ⟨b.steps.trans (by decide), b.ordinary, b.blocks, b.full⟩

theorem cycles_le {α : Type} {r : Report α} (p : Limits k l r) : r.cycles ≤ 2500 := by
  have cap : ∀ k l : Fin 4, treeOrdinary k l + 130 * treeBlocks k l ≤ 2500 := by decide +kernel
  exact (Nat.add_le_add p.ordinary (Nat.mul_le_mul_left _ p.blocks)).trans (cap k l)

end Alias29.U2752.Verifier.PathFull
