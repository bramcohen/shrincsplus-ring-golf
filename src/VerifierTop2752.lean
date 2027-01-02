import VerifierTopSteps

/-! From the last HT3 edge through HALT on the 2,752-byte verifier.
The node-radix failure makes no oracle call. Both orders on the
continuing path use the same root computation as key generation. -/
namespace Alias29.U2752.Verifier.Last
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup Alias29.Images.Pk
open Uniform2752.Digest (Token)
set_option autoImplicit false

variable {s t : MachineState} {q : Field139} {m : Token} {x : Node} {pk : PublicKey}

/-- An out-of-range candidate executes the rejecting HALT, even if
the supplied key would otherwise match. -/
theorem Rejected.execute (r : Rejected s t) (fuel : ℕ) :
    Riscv.execute image (fuel + 53) s = pure ⟨.failure, t, 86, 0⟩ := by
  rw [show fuel + 53 = fuel + 1 + 52 from rfl, r.steps.execute,
    execute_halt fuel r.halt r.mode, r.status, map_pure]
  rfl

/-- The transferred pair is a function of the entry words alone. -/
def pair (q : Field139) (m : Token) (x : Node) (pk : PublicKey) (dir : Word) :=
  ordered dir x (BitVec.ofNat 128 (candidate q m x pk))

structure Outcome (dir : Word) (pk : PublicKey) (r : Execution) (computed : PublicKey)
    (blocks calls : ℕ) : Prop where
  result : r.exit = if computed = pk then .success else .failure
  status : r.state.getReg .x10 = if computed = pk then 0 else 1
  key : KeyExit.Stored r.state pk
  cycles : r.cycles = count dir + 33 + 490
  compressions : r.compressions = 3
  charged : blocks = 3
  queries : calls = 3

/-- Prefix the comparison's query-by-query simulation by the straight
line and the two branches. The fuel includes the final ECALL. -/
theorem Entry.sim (e : Entry s q m x pk) (ok : candidate q m x pk < 131 * 2^120)
    (fuel : ℕ) :
    let dir := s.getReg .x22
    ExecSim (Outcome dir pk) (Riscv.execute image (fuel + 79 + count dir) s)
      (root (pair q m x pk dir)) := by
  obtain ⟨t, steps, ready, _⟩ := e.advance ok
  dsimp only
  rw [steps.execute]
  apply ExecSim.map_left
  refine (ready.sim (fuel := fuel+79) (by omega)).conseq ?_
  intro r computed blocks calls h
  refine ⟨h.result, h.status, h.key, ?_, ?_, h.charged, h.queries⟩
  · simp only [Execution.charge, h.cycles]
  · simp only [Execution.charge, Nat.zero_add, h.compressions]

theorem Entry.execute (e : Entry s q m x pk) (ok : candidate q m x pk < 131 * 2^120)
    (h : Hash) (fuel : ℕ) :
    let dir := s.getReg .x22
    let exec := Riscv.execute image (fuel + 79 + count dir) s
    Outcome dir pk (evalWithAnswerFn h exec)
      (evalWithAnswerFn h (root (pair q m x pk dir)))
      (ShrincsGolfCandidate.S2795.Scheme.compBlocks h exec) (hashCalls h exec) := by
  have sim := e.sim ok fuel
  dsimp only
  rw [sim.compBlocks_eq, sim.hashCalls_eq]
  exact sim.eval h

private theorem root_mod (h : Hash) (dir : Word) (x y : Node) :
    (evalWithAnswerFn h (root (ordered dir x y))).toNat % 5 = pkSumOf x y := by
  simp only [root, repeats, evalWithAnswerFn_bind, evalWithAnswerFn_pure, pkRootOf_nat,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (pkSumOf_lt _ _)]
  unfold ordered
  split
  · rfl
  · exact congrArg (· % 5) (Nat.add_comm _ _)

/-- For matched children, the opposite child's quotient and token
are enough to recover it and accept the key from the ordered root. -/
theorem Entry.roundtrip (e : Entry s q m x pk) (h : Hash) (fuel : ℕ) (y : Node)
    (bound : y.toNat < 131 * 2^120)
    (field : q.val = y.toNat / 2^19 / (5 * 75723))
    (mark : m.val = y.toNat / 2^19 / 5 % 75723)
    (label : x.toNat % 2^19 = y.toNat % 2^19)
    (key : evalWithAnswerFn h (root (ordered (s.getReg .x22) x y)) = pk) :
    let exec := Riscv.execute image (fuel + 79 + count (s.getReg .x22)) s
    (evalWithAnswerFn h exec).exit = .success := by
  have eq := recover q m x y pk field mark label (by rw [← key, root_mod])
  have result := (e.execute (eq.trans_lt bound) h fuel).result
  have same : pair q m x pk (s.getReg .x22) = ordered (s.getReg .x22) x y := by
    rw [pair, eq, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rwa [same, key, if_pos rfl] at result

/-- Append to the HT3 path before the three-block comparison stage. -/
def stage (pk : PublicKey) :
    VerifyStages.Stage image (fun s => ∃ q m x, Entry s q m x pk)
      (fun t => ∃ p, Compare.Entry t p pk) 0 := by
  refine ⟨0, 95, le_rfl, ?_⟩
  rintro s ⟨q, m, x, e⟩
  by_cases ok : candidate q m x pk < 131 * 2^120
  · obtain ⟨_, steps, ready, _⟩ := e.advance ok
    exact .weaken (.steps steps (.next ⟨_, ready⟩)) le_rfl (by unfold count; split <;> decide)
  · obtain ⟨_, r⟩ := e.reject (not_lt.mp ok)
    exact .weaken (.steps r.steps (.stop r.halt (by rw [r.mode]; rfl))) le_rfl (by decide)

/-- Includes every fuel cutoff, with the successful and rejecting
paths under the same three-block bound. -/
theorem Entry.within (e : Entry s q m x pk) : Segment.Within image s 3 195 :=
  (((stage pk).run s ⟨q, m, x, e⟩).bind (Compare.finish pk).run).sound

end Alias29.U2752.Verifier.Last
