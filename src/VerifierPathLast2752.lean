import VerifierPathHandoff

/-! From the completed HT3 climb through the last ECALL. A candidate
outside the node radix never reaches the three comparison queries. -/
namespace Alias29.U2752.Verifier.PathLast
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup (Node)
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open Uniform2752.Digest (Token)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

variable {k : Fin 4} {sig : Wire.Sig2752 k} {s t : MachineState}
  {x : Node} {dir : Word} {m : Token} {pk : PublicKey}

/-- The formula for the comparison key is independent of machine
state. It is used only after the reconstructed sibling passes. -/
def calculated (h : Hash) (sig : Wire.Sig2752 k) (m : Token) (x : Node) (pk : PublicKey)
    (dir : Word) : PublicKey :=
  evalWithAnswerFn h (Alias29.Images.Pk.root (Last.pair sig.top m x pk dir))

def terminalCost (sig : Wire.Sig2752 k) (m : Token) (x : Node) (pk : PublicKey)
    (dir : Word) : ExecCost :=
  if Last.candidate sig.top m x pk < 131 * 2^120 then
    ⟨146 + dir.toNat % 2, 590 + dir.toNat % 2, 3, 3⟩
  else ⟨59, 92, 0, 0⟩

structure Outcome (pk : PublicKey) (accepts : Prop) (cost : ExecCost) (r : Execution)
    (blocks calls : ℕ) : Prop where
  success : r.exit = .success ↔ accepts
  failure : r.exit = .failure ↔ ¬ accepts
  status : r.state.getReg .x10 = if r.exit = .success then 0 else 1
  key : KeyExit.Stored r.state pk
  cycles : r.cycles = cost.cycles
  compressions : r.compressions = cost.blocks
  charged : blocks = cost.blocks
  queries : calls = cost.calls

/-- The direction is the one left by the loop. No extra path
record or control row is needed at HT3. -/
theorem Climb.top_entry (c : Climb s t sig 3 x dir)
    (field : Last.wide (s.getMem 12608) (s.getMem 12616) = sig.top.val)
    (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk) :
    ∃ u, Steps image t 6 6 u ∧ u.getReg .x22 = dir ∧ Last.Entry u sig.top m x pk := by
  obtain ⟨u, steps, index, entry⟩ := c.toComplete.top c.reader
    (BitVec.eq_of_toNat_eq c.layer) (q := sig.top) (m := m) field mark key
  rw [c.current, BitVec.ofNat_toNat, BitVec.setWidth_eq] at entry
  exact ⟨u, steps, index.trans (c.index.symm.trans c.direction), entry⟩

/-- The out-of-range case reaches the early HALT, independently of
the oracle and without invoking the key computation. -/
theorem Climb.top_reject (c : Climb s t sig 3 x dir)
    (field : Last.wide (s.getMem 12608) (s.getMem 12616) = sig.top.val)
    (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk)
    (bad : 131 * 2^120 ≤ Last.candidate sig.top m x pk) :
    ∃ v, v.pc = 12208 ∧ v.getReg .x10 = 1 ∧ KeyExit.Stored v pk ∧
      ∀ fuel, Riscv.execute image (fuel + 59) t = pure ⟨.failure, v, 92, 0⟩ := by
  obtain ⟨u, steps, _, entry⟩ := c.top_entry field mark key
  obtain ⟨v, r⟩ := entry.reject bad
  refine ⟨v, r.pc, r.status, entry.key.keep (r.mem 32) (r.mem 40), ?_⟩
  intro fuel
  rw [show fuel + 59 = fuel + 53 + 6 from rfl, steps.execute, r.execute, map_pure]
  rfl

private theorem compared {r : Execution} {computed : PublicKey} {blocks calls : ℕ}
    (out : Last.Outcome dir pk r computed blocks calls) :
    Outcome pk (computed = pk) ⟨146 + dir.toNat % 2, 590 + dir.toNat % 2, 3, 3⟩
      (r.charge 6 0) blocks calls := by
  refine ⟨?_, ?_, ?_, out.key, ?_, ?_, out.charged, out.queries⟩
  · by_cases h : computed = pk <;> simp [Execution.charge, out.result, h]
  · by_cases h : computed = pk <;> simp [Execution.charge, out.result, h]
  · by_cases h : computed = pk <;> simp [Execution.charge, out.result, out.status, h]
  · change 6 + r.cycles = 590 + dir.toNat % 2
    rw [out.cycles, Last.count]
    split <;> omega
  · simp only [Execution.charge, Nat.zero_add, out.compressions]

/-- Either the range test fails without a query, or all three
queries determine the key comparison. Both paths include HALT. -/
theorem Climb.terminal (c : Climb s t sig 3 x dir)
    (field : Last.wide (s.getMem 12608) (s.getMem 12616) = sig.top.val)
    (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk)
    (h : Hash) (fuel : ℕ) :
    let cost := terminalCost sig m x pk dir
    let exec := Riscv.execute image (fuel + cost.steps) t
    Outcome pk (Last.candidate sig.top m x pk < 131 * 2^120 ∧ calculated h sig m x pk dir = pk)
      cost (evalWithAnswerFn h exec) (compBlocks h exec) (hashCalls h exec) := by
  dsimp only [terminalCost]
  by_cases ok : Last.candidate sig.top m x pk < 131 * 2^120
  · obtain ⟨u, steps, index, entry⟩ := c.top_entry field mark key
    simp only [ok, if_true, true_and]
    have eq : fuel + (146 + dir.toNat % 2) = fuel + 79 + Last.count dir + 6 := by
      unfold Last.count
      split <;> omega
    rw [eq, steps.execute, evalWithAnswerFn_map, compBlocks_map, hashCalls_map]
    have out := entry.execute ok h fuel
    dsimp only at out
    rw [index] at out
    exact compared out
  · obtain ⟨v, _, status, kept, halt⟩ := c.top_reject field mark key (not_lt.mp ok)
    simp only [ok, if_false, false_and, halt, evalWithAnswerFn_pure]
    exact ⟨by simp, by simp, status, kept, rfl, rfl, rfl, rfl⟩

/-- Tightness on both HT3 routes. One fewer instruction leaves the
machine at the actual HALT, having charged every compression already. -/
theorem Climb.before_halt (c : Climb s t sig 3 x dir)
    (field : Last.wide (s.getMem 12608) (s.getMem 12616) = sig.top.val)
    (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk) (h : Hash) :
    let cost := terminalCost sig m x pk dir
    let r := evalWithAnswerFn h (Riscv.execute image (cost.steps - 1) t)
    r.exit = .unfinished ∧ r.cycles + 1 = cost.cycles ∧ r.compressions = cost.blocks ∧
      fetch image r.state = some (.base .ECALL) ∧ r.state.getReg .x5 = 1 := by
  obtain ⟨u, steps, index, entry⟩ := c.top_entry field mark key
  dsimp only [terminalCost]
  by_cases ok : Last.candidate sig.top m x pk < 131 * 2^120
  · obtain ⟨v, toKey, ready, _⟩ := entry.advance ok
    rw [index] at toKey
    have eq : 146 + dir.toNat % 2 - 1 = 78 + Last.count dir + 6 := by
      unfold Last.count
      split <;> omega
    simp only [if_pos ok]
    rw [eq, steps.execute, toKey.execute, evalWithAnswerFn_map, evalWithAnswerFn_map]
    obtain ⟨exit, cycles, blocks, halt, mode⟩ := ready.at_78 h
    refine ⟨exit, ?_, ?_, halt, mode⟩
    · simp only [Execution.charge, cycles, Last.count]
      split <;> omega
    · simp only [Execution.charge, blocks, Nat.zero_add]
  · obtain ⟨v, rejected⟩ := entry.reject (not_lt.mp ok)
    simp only [if_neg ok]
    rw [show 59 - 1 = 0 + 52 + 6 from rfl, steps.execute, rejected.steps.execute,
      Riscv.execute, map_pure, map_pure, evalWithAnswerFn_pure]
    exact ⟨rfl, rfl, rfl, rejected.halt, rejected.mode⟩

end Alias29.U2752.Verifier.PathLast
