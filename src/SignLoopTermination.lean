import Keygen2752
import TerminationCases
import VerificationWholeRun

/-! Section 3.7. Termination of a two-counter signing loop without a
compression cutoff. A scan can skip, enter a paid attempt, or stop.
A paid attempt can return to the loop or stop, including on successful
issue. Every stop and fault keeps its segment's costs. The image must
supply the register assignment, invariant and local paths. -/

namespace Alias29.U2752.SignLoop
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
set_option autoImplicit false

/-- One copy for compression blocks and one for ordinary cycles. -/
structure Prices where
  entry : Nat
  scan : Nat
  attempt : Nat
  finish : Nat

/-- Every visit uses a scan. At most one paid attempt can follow it. -/
def Prices.rest (p : Prices) (n k : Nat) :=
  p.scan * n + p.attempt * min n k + p.finish

def Prices.total (p : Prices) (n k : Nat) := p.entry + p.rest n k

theorem Prices.visit (p : Prices) (n k : Nat) :
    p.rest (n+1) (k+1) = p.scan + (p.attempt + p.rest n k) := by
  simp only [rest, Nat.succ_min_succ, Nat.mul_succ]
  omega

theorem Prices.skip (p : Prices) (n k : Nat) :
    p.rest n (k+1) ≤ p.attempt + p.rest n k := by
  have h := Nat.mul_le_mul_left p.attempt (show min n (k+1) ≤ min n k + 1 by omega)
  rw [Nat.mul_succ] at h
  unfold rest
  omega

structure Plan where
  blocks : Prices
  ordinary : Prices

def Plan.cycles (p : Plan) (fuel slots : Nat) :=
  p.ordinary.total fuel slots + ORACLE_QUERY_RISCV_CYCLES * p.blocks.total fuel slots

/-- The scan index counts up to the fuel register, and the rejection
count up to a fixed bound. The assignment in Alias29RetryCount is
`⟨.x18, .x19, .x20⟩`. -/
structure Registers where
  index : Reg
  limit : Reg
  used : Reg

namespace Registers

def start (r : Registers) (fuel : Nat) (s : MachineState) :=
  s.getReg r.index = 0#64 ∧ (s.getReg r.limit).toNat = fuel ∧ s.getReg r.used = 0#64

def advance (r : Registers) (s t : MachineState) (retry : Bool) :=
  t.getReg r.index = s.getReg r.index + 1 ∧ t.getReg r.limit = s.getReg r.limit ∧
  t.getReg r.used = if retry then s.getReg r.used + 1 else s.getReg r.used

def left (r : Registers) (slots n k : Nat) (s : MachineState) :=
  (s.getReg r.index).toNat + n = (s.getReg r.limit).toNat ∧
  (s.getReg r.used).toNat + k = slots

/-- In a live iteration both word increments are exact, even on the
last scan or rejection. -/
theorem decrease {r : Registers} {slots n k : Nat} {s t : MachineState} {retry : Bool}
    (fits : slots < 2^64) (live : r.left slots (n+1) (k+1) s)
    (step : r.advance s t retry) : r.left slots n (if retry then k else k+1) t := by
  obtain ⟨a, b⟩ := live
  have limit := (s.getReg r.limit).isLt
  have inc {x : Word} (h : x.toNat + 1 < 2^64) : (x + 1).toNat = x.toNat + 1 := by
    rw [BitVec.toNat_add, show (1 : Word).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
  unfold left
  rw [step.1, step.2.1, step.2.2, inc (by omega)]
  cases retry <;> simp only [Bool.false_eq_true, if_false, if_true]
  · omega
  · rw [inc (by omega)]
    omega

end Registers

/-- Only continuing paths need to re-establish the loop invariant.
A skip returns directly from the scan. A retry passes through the
second segment. Each HALT, fault or failed fetch ends its own branch. -/
structure Local (im : Image) (p : Plan) (r : Registers) (slots : Nat)
    (ready : MachineState → Prop) : Prop where
  exit : ∀ s, ready s →
    ((s.getReg r.limit).toNat ≤ (s.getReg r.index).toNat ∨ slots ≤ (s.getReg r.used).toNat) →
    Segment im (fun _ => False) s p.blocks.finish p.ordinary.finish
  step : ∀ s, ready s →
    (s.getReg r.index).toNat < (s.getReg r.limit).toNat → (s.getReg r.used).toNat < slots →
    Segment im (fun t => (ready t ∧ r.advance s t false) ∨
      Segment im (fun u => ready u ∧ r.advance s u true) t p.blocks.attempt p.ordinary.attempt)
      s p.blocks.scan p.ordinary.scan

variable {im : Image} {p : Plan} {r : Registers} {slots fuel : Nat}
  {ready : MachineState → Prop} {s : Submission}

theorem Local.close (paths : Local im p r slots ready) (fits : slots < 2^64)
    (n k : Nat) (t : MachineState) (ht : ready t) (count : r.left slots n k t) :
    Segment im (fun _ => False) t (p.blocks.rest n k) (p.ordinary.rest n k) := by
  induction n generalizing k t with
  | zero =>
    have := count.1
    exact (paths.exit t ht (Or.inl (by omega))).weaken
      (by unfold Prices.rest; omega) (by unfold Prices.rest; omega)
  | succ n ih =>
    cases k with
    | zero =>
      have := count.2
      exact (paths.exit t ht (Or.inr (by omega))).weaken
        (by unfold Prices.rest; omega) (by unfold Prices.rest; omega)
    | succ k =>
      have a := count.1
      have b := count.2
      rw [Prices.visit, Prices.visit]
      refine (paths.step t ht (by omega) (by omega)).bind ?_
      rintro u (⟨hu, skip⟩ | paid)
      · exact (ih (k+1) u hu (Registers.decrease fits count skip)).weaken
          (Prices.skip _ _ _) (Prices.skip _ _ _)
      · exact paid.bind fun v hv => ih k v hv.1 (Registers.decrease fits count hv.2)

/-- Entry may fail during preparation. All paths reaching the loop
must initialize the actual counters. The invariant may depend on input. -/
def Checked (s : Submission) (p : Plan) (r : Registers) (fuel slots : Nat) : Prop :=
  ∀ i : Input s.sizes .sign, ∃ ready : MachineState → Prop,
    Segment (s.image .sign) (fun t => ready t ∧ r.start fuel t)
      (initialState s .sign i) p.blocks.entry p.ordinary.entry ∧
    Local (s.image .sign) p r slots ready

theorem Checked.close (paths : Checked s p r fuel slots) (fits : slots < 2^64)
    (i : Input s.sizes .sign) :
    Segment (s.image .sign) (fun _ => False) (initialState s .sign i)
      (p.blocks.total fuel slots) (p.ordinary.total fuel slots) := by
  obtain ⟨_, entry, loop⟩ := paths i
  refine entry.bind ?_
  rintro t ⟨ht, hi, hl, hu⟩
  apply loop.close fits fuel slots t ht
  simp [Registers.left, hi, hl, hu]

/-- No compression or cycle premise on the whole execution. The bounds
also hold on faulting runs and when the instruction limit cuts a run short. -/
theorem Checked.run (paths : Checked s p r fuel slots) (fits : slots < 2^64)
    (h : Hash) (i : Input s.sizes .sign) :
    let e := evalWithAnswerFn h (s.run .sign i)
    e.compressions ≤ p.blocks.total fuel slots ∧ e.cycles ≤ p.cycles fuel slots := by
  obtain ⟨hb, ho⟩ := (paths.close fits i).sound h CYCLE_LIMIT
  have hc := Nat.add_le_add ho (Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hb)
  rw [Execution.residual_add (execute_hashCharged _ h _ _)] at hc
  dsimp only
  rw [s.run_compressions, s.run_cycles]
  exact ⟨hb, hc⟩

/-- The signing premise of `completeness_2752_terminating`. -/
theorem Checked.terminates (paths : Checked s p r fuel slots) (fits : slots < 2^64)
    (room : p.cycles fuel slots < CYCLE_LIMIT) (h : Hash) (i : Input s.sizes .sign) :
    (evalWithAnswerFn h (s.run .sign i)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt (paths.run fits h i).2 room

theorem Checked.not_unfinished (paths : Checked s p r fuel slots) (fits : slots < 2^64)
    (room : p.cycles fuel slots < CYCLE_LIMIT) (h : Hash) (i : Input s.sizes .sign) :
    (evalWithAnswerFn h (execute (s.image .sign) CYCLE_LIMIT
      (initialState s .sign i))).exit ≠ .unfinished := by
  have bound := paths.terminates fits room h i
  rw [s.run_cycles] at bound
  exact fun hu => (not_le_of_gt bound) (execute_unfinished_steps_le _ h _ _ hu)

/-- Termination of all three programs from the local image obligations.
Verification needs only the machine limit for this field. -/
theorem termination_of_local_paths {A : Type} {b : Keygen.Budget} {d : Keygen.Plan A}
    {v : VerifyPlan} {ordinary : Nat}
    (key : ∀ sk, Keygen.Local s b d sk) (keyRoom : b.bound < CYCLE_LIMIT)
    (sign : Checked s p r fuel slots) (fits : slots < 2^64)
    (signRoom : p.cycles fuel slots < CYCLE_LIMIT)
    (verify : CheckedVerify s v ordinary) (verifyRoom : verifyCycles v ordinary < CYCLE_LIMIT) :
    s.Termination := by
  refine s.termination_of_cases (Keygen.total_and_terminates key keyRoom).2
    (sign.terminates fits signRoom) ?_
  intro h i
  rw [s.run_cycles]
  exact lt_of_le_of_lt (verify_whole_run verify verifyRoom h i).2.2.1 verifyRoom

/-- Reference prices from Alias29.Cycles. Split its once-only ordinary
allowance between startup and exhaustion. The image must justify that split. -/
def reference (finish : Nat) : Plan where
  blocks := ⟨Cycles.once, 1, Cycles.attempt, 0⟩
  ordinary := ⟨Cycles.onceAux - finish, 120, Cycles.attemptAux, finish⟩

theorem reference_eq {finish : Nat} (h : finish ≤ Cycles.onceAux) (n k : Nat) :
    (reference finish).cycles n k = Cycles.sign n (min n k) := by
  have ordinary : (reference finish).ordinary.total n k =
      Cycles.onceAux + (120*n + min n k * Cycles.attemptAux) := by
    simp only [reference, Prices.total, Prices.rest]
    rw [Nat.add_comm _ finish, ← Nat.add_assoc, Nat.sub_add_cancel h, Nat.mul_comm Cycles.attemptAux]
  have blocks : (reference finish).blocks.total n k =
      Cycles.once + n + min n k * Cycles.attempt := by
    simp only [reference, Prices.total, Prices.rest, Nat.add_zero, Nat.one_mul]
    rw [Nat.mul_comm Cycles.attempt, Nat.add_assoc]
  rw [Plan.cycles, ordinary, blocks, Nat.add_comm, Cycles.sign]
  simp only [ORACLE_QUERY_RISCV_CYCLES, Nat.add_assoc, Nat.mul_comm 120]

/-- The reference cycle bounds fit even though the modelled block
allowances exceed the 94,561,149-block cutoff in both cases. -/
theorem reference_limits {finish : Nat} (h : finish ≤ Cycles.onceAux) :
    (reference finish).blocks.total (2^25) 26 = 227268934 ∧
    (reference finish).cycles (2^25) 26 = 59467914658 ∧
    (reference finish).cycles (2^25) 26 < CYCLE_LIMIT ∧
    (reference finish).blocks.total (2^26) 26 = 260823366 ∧
    (reference finish).cycles (2^26) 26 = 67856522658 ∧
    (reference finish).cycles (2^26) 26 < CYCLE_LIMIT := by
  rw [reference_eq h, reference_eq h]
  unfold reference
  dsimp only
  decide +kernel

#print axioms Prices.visit
#print axioms Prices.skip
#print axioms Registers.decrease
#print axioms Local.close
#print axioms Checked.close
#print axioms Checked.run
#print axioms Checked.terminates
#print axioms Checked.not_unfinished
#print axioms termination_of_local_paths
#print axioms reference_eq
#print axioms reference_limits
end Alias29.U2752.SignLoop

-- rss41002
