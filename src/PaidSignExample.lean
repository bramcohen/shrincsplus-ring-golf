import PaidSignAverage
import Admission2752
import InitialStateStackPointer

/-! Exercise the paid path proof with two visits and one rejection
slot. The first visit skips, the second retries, then exhaustion costs
one more block before a failed fetch. The charges and decisions ignore
the answers. This checks the accounting without assuming successful
signing or implementing the candidate's salt or signature routines. -/

namespace Alias29.U2752.PaidSign.Example
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Contest Alias29.SignRetry SignLoop
set_option autoImplicit false

/-- Set the scan limit and 64-byte HASH length, make two calls for
a skip and a retry, and pay for a final call before a failed fetch. -/
def code : Image :=
  ⟨[0x00200993, 0x04000593, 0x73, 0x00190913, 0x73, 0x00190913, 0x001a0a13, 0x73], []⟩

def halt : Image := ⟨[0x00100293, 0x73], []⟩
def s := submission halt code halt
def counters : Registers := ⟨.x18, .x19, .x20⟩
def loop : PaidLoop Unit (BitVec 256) where
  visit := fun n _ _ _ => if n = 0 then .retry () else .skip ()
  charge := fun _ _ _ _ => 1
  setup := 1
  start := ()

def first (u : MachineState) := execInstrBr (execInstrBr u (.ADDI .x19 .x0 2)) (.ADDI .x11 .x0 64)
def reply (u : MachineState) (h : Hash) := writeHash u (h (hashInput u))
def skip (u : MachineState) (h : Hash) := execInstrBr (reply u h) (.ADDI .x18 .x18 1)
def retry (u : MachineState) (h : Hash) := execInstrBr (skip u h) (.ADDI .x20 .x20 1)

def Prepared (u : MachineState) := u.getReg .x5 = 0 ∧ u.getReg .x10 = 0 ∧
  u.getReg .x11 = 64 ∧ u.getReg .x12 = 0

inductive Scan : Ready Unit where
  | start {u} : Prepared u → u.pc = 4104#64 → Scan 2 1 () u
  | second {u} : Prepared u → u.pc = 4112#64 → Scan 1 1 () u
  | endScan {u} : Prepared u → u.pc = 4124#64 → Scan 0 0 () u

theorem add {u : MachineState} (rd rs : Reg) (n : BitVec 12)
    (op : fetch code u = some (.base (.ADDI rd rs n))) :
    Steps code u 1 1 (execInstrBr u (.ADDI rd rs n)) :=
  .step op rfl (.refl _)

theorem hash {u : MachineState} {h : Hash} {post : MachineState → Prop}
    (op : fetch code u = some (.base .ECALL)) (v : Prepared u)
    (tail : Piece code h post (reply u h) 0) :
    Piece code h post u 1 := by
  obtain ⟨mode, src, len, dst⟩ := v
  have valid : hashArgumentsValid u = true := by
    rw [hashArgumentsValid, src, len, dst]; decide
  have cost : (hashInput u).blocks = 1 := by
    simp only [hashInput, Query.blocks, len]; decide
  obtain ⟨k, rest⟩ := tail
  refine ⟨k, ?_⟩
  have done : FixedSegment code h post u ((hashInput u).blocks + 0) k :=
    .hash op mode valid rest
  simpa only [cost, Nat.add_zero] using done

theorem visits (entry : MachineState) (h : Hash) :
    Attempts code h entry counters 2 1 loop Scan 1 := by
  constructor
  · intro n hn k hk stop x u hi left
    cases hi with
    | start => omega
    | second => omega
    | endScan v pc =>
      have final : (reply u h).pc = 4128#64 := by
        change u.pc + 4 = _
        rw [pc]; rfl
      have miss : fetch code (reply u h) = none := by rw [fetch, final]; rfl
      exact hash (by rw [fetch, pc]; rfl) v ⟨_, .closed (.miss miss)⟩
  · intro n hn k hk x u hi left
    cases hi with
    | start v pc =>
      have pc' : (reply u h).pc = 4108#64 := by change u.pc + 4 = _; rw [pc]; rfl
      have inc : fetch code (reply u h) = some (.base (.ADDI .x18 .x18 1)) := by
        rw [fetch, pc']; rfl
      refine hash (by rw [fetch, pc]; rfl) v
        ⟨_, .steps (add .x18 .x18 1 inc) (.next ?_)⟩
      have next : (skip u h).pc = 4112#64 := by change (reply u h).pc + 4 = _; rw [pc']; rfl
      exact ⟨.second ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩ next, rfl, rfl, rfl⟩
    | second v pc =>
      have pc' : (reply u h).pc = 4116#64 := by change u.pc + 4 = _; rw [pc]; rfl
      have pc'' : (skip u h).pc = 4120#64 := by change (reply u h).pc + 4 = _; rw [pc']; rfl
      have inc : fetch code (reply u h) = some (.base (.ADDI .x18 .x18 1)) := by
        rw [fetch, pc']; rfl
      have dec : fetch code (skip u h) = some (.base (.ADDI .x20 .x20 1)) := by
        rw [fetch, pc'']; rfl
      refine hash (by rw [fetch, pc]; rfl) v
        ⟨_, .steps (add .x18 .x18 1 inc) (.steps (add .x20 .x20 1 dec) (.next ?_))⟩
      have next : (retry u h).pc = 4124#64 := by change (skip u h).pc + 4 = _; rw [pc'']; rfl
      exact ⟨.endScan ⟨v.1, v.2.1, v.2.2.1, v.2.2.2⟩ next, rfl, rfl, rfl⟩

theorem from_regs (u : MachineState) (h : Hash) (pc : u.pc = 4096#64)
    (regs : ∀ r, r ≠ .x2 → u.getReg r = 0#64) : Paths code h u counters 2 1 loop := by
  refine ⟨Scan, 0, 1, le_rfl, ?_, visits _ _⟩
  let t := execInstrBr u (.ADDI .x19 .x0 2)
  have pc' : t.pc = 4100#64 := by change u.pc + 4 = _; rw [pc]; rfl
  have f : fetch code t = some (.base (.ADDI .x11 .x0 64)) := by rw [fetch, pc']; rfl
  refine ⟨_, .steps (add .x19 .x0 2 (by rw [fetch, pc]; rfl))
    (.steps (add .x11 .x0 64 f) (.next ?_))⟩
  have next : (first u).pc = 4104#64 := by change t.pc + 4 = _; rw [pc']; rfl
  exact ⟨.start ⟨regs .x5 (by decide), regs .x10 (by decide), rfl, regs .x12 (by decide)⟩ next,
    regs .x18 (by decide), rfl, regs .x20 (by decide)⟩

theorem paths (sk : SecretKey) (m : Message) (h : Hash) :
    Paths code h (initialState s .sign (sk, m)) counters 2 1 loop :=
  from_regs _ _ (initialState_pc ..) (initialState_getReg_other s .sign (sk, m))

noncomputable def value (n _ : Nat) (_ : Unit) := blockRate BUDGET_SIGN ^ n

theorem check : loop.Bound 2 1 (fun _ => True) value := by
  refine ⟨trivial, ?_, ?_, ?_, ?_⟩
  · intros; simp [value]
  · intros; exact one_le_pow₀ (blockRate_one _)
  · intro n hn k hk x hx a
    simp [loop]; split <;> trivial
  · intro n hn k hk x hx
    by_cases h : n = 0 <;> simp [loop, h, PaidLoop.stepPrice, PaidLoop.continuation,
      value, pow_succ']

noncomputable def evidence (sk : SecretKey) (lost : OracleComp HashSpec Bool) :
    PaidSign.Evidence s sk lost Unit where
  fuel := 2
  slots := 1
  len := by decide
  fits := by decide
  regs := counters
  loop := fun _ _ => loop
  safe := fun _ _ _ => True
  value := fun _ _ => value
  paths := paths sk
  valid := fun _ _ => check
  initial := by
    simp only [Fintype.expect_const, initialPrice, loop, value, ← pow_add]
    rw [blockRate, ← Real.rpow_mul_natCast (by norm_num), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num [BUDGET_SIGN])

/-- The direct sign run itself has the bound even on a hash where the
key event is true. The extra block for exhaustion is reserved at setup. -/
theorem direct (sk : SecretKey) (m : Message) (h : Hash) :
    (evalWithAnswerFn h (s.run .sign (sk, m))).compressions ≤ 3 :=
  Paths.run (sub := s) (i := (sk, m)) (paths sk m h) (by decide)

theorem budget (sk : SecretKey) :
    s.budgetMoment sk .sign BUDGET_SIGN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER :=
  (evidence sk (pure true)).signing

#print axioms paths
#print axioms direct
#print axioms budget
end Alias29.U2752.PaidSign.Example
