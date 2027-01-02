import SignLoopTermination
import VerificationFixedHash

/-! See docs/reduction/SignLogCapTermination2752.md. -/
namespace Alias29.U2752.LogCap
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open SignLoop (Prices Plan)
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def plan : Plan where
  blocks := ⟨650000,1,9000000,0⟩
  ordinary := ⟨4415500000,470,2830000000,1000000⟩

abbrev Active (i j : ℕ) := j < 15 ∧ i + 2^21*j < 2^25

def budget (p : Prices) (i j : ℕ) : ℕ :=
  if Active i j then
    p.scan * (2^25 - i - 2^21*j) + p.attempt + (14-j)*(p.attempt - 2^21*p.scan) + p.finish
  else p.finish

theorem bounds (i j : ℕ) (live : Active i j) (p : Prices)
    (row : p = plan.blocks ∨ p = plan.ordinary) :
    p.scan ≤ budget p i j ∧
    budget p (i+1) j ≤ budget p i j - p.scan ∧
    p.attempt + budget p (i+1) (j+1) ≤ budget p i j - p.scan := by
  unfold budget
  rw [if_pos live]
  unfold Active at *
  rcases row with rfl | rfl <;> dsimp only [plan] <;> split_ifs <;> omega

abbrev Index := ℕ → ℕ → MachineState → Prop

def Cut (ready : Index) (i j : ℕ) (t : MachineState) : Prop :=
  ready i j t ∨ (¬ Active i j ∧ t.pc = 0x136c)

def Done (_ : MachineState) : Prop := False

structure Loop (im : Image) (h : Hash) (ready pay : Index) : Prop where
  active : ∀ i j t, ready i j t → Active i j
  paying : ∀ i j t, pay i j t → Active i j
  scan : ∀ i j t, ready i j t →
    FixedSegment im h (fun u => Cut ready (i+1) j u ∨ pay i j u) t 1 470
  paid : ∀ i j t, pay i j t → FixedSegment im h (Cut ready (i+1) (j+1)) t 9000000 2830000000
  reject : ∀ t : MachineState, t.pc = 0x136c → FixedSegment im h Done t 0 3

def Local (s : Submission) (h : Hash) (x : Input s.sizes .sign) : Prop :=
  ∃ ready pay : Index,
    FixedSegment (s.image .sign) h (ready 0 0) (initialState s .sign x) 650000 4415500000 ∧
    Loop (s.image .sign) h ready pay

variable {im : Image} {h : Hash} {ready pay : Index}

theorem close_plan (pl : Plan)
    (hb : ∀ i j, Active i j → pl.blocks.scan ≤ budget pl.blocks i j ∧
      budget pl.blocks (i+1) j ≤ budget pl.blocks i j - pl.blocks.scan ∧
      pl.blocks.attempt + budget pl.blocks (i+1) (j+1) ≤ budget pl.blocks i j - pl.blocks.scan)
    (ho : ∀ i j, Active i j → pl.ordinary.scan ≤ budget pl.ordinary i j ∧
      budget pl.ordinary (i+1) j ≤ budget pl.ordinary i j - pl.ordinary.scan ∧
      pl.ordinary.attempt + budget pl.ordinary (i+1) (j+1) ≤ budget pl.ordinary i j - pl.ordinary.scan)
    (hf0 : 0 ≤ pl.blocks.finish) (hf3 : 3 ≤ pl.ordinary.finish)
    (act : ∀ i j t, ready i j t → Active i j)
    (scan : ∀ i j t, ready i j t →
      FixedSegment im h (fun u => Cut ready (i+1) j u ∨ pay i j u) t pl.blocks.scan pl.ordinary.scan)
    (paid : ∀ i j t, pay i j t →
      FixedSegment im h (Cut ready (i+1) (j+1)) t pl.blocks.attempt pl.ordinary.attempt)
    (rej : ∀ t : MachineState, t.pc = 0x136c → FixedSegment im h Done t 0 3)
    (n i j : ℕ) (t : MachineState) (left : 2^25 - i = n) (cut : Cut ready i j t) :
    FixedSegment im h Done t (budget pl.blocks i j) (budget pl.ordinary i j) := by
  induction n generalizing i j t with
  | zero =>
    rcases cut with live | ⟨off,pc⟩
    · have := act i j t live; unfold Active at this; omega
    · rw [budget, if_neg off, budget, if_neg off]
      exact (rej t pc).weaken hf0 hf3
  | succ n ih =>
    rcases cut with live | ⟨off,pc⟩
    · have next : 2^25 - (i+1) = n := by omega
      have a := act i j t live
      obtain ⟨b,bskip,bpay⟩ := hb i j a
      obtain ⟨o,oskip,opay⟩ := ho i j a
      rw [← Nat.add_sub_of_le b, ← Nat.add_sub_of_le o]
      refine (scan i j t live).bind ?_
      rintro u (skip | hit)
      · exact (ih (i+1) j u next skip).weaken bskip oskip
      · exact ((paid i j u hit).bind (fun v c => ih (i+1) (j+1) v next c)).weaken bpay opay
    · rw [budget, if_neg off, budget, if_neg off]
      exact (rej t pc).weaken hf0 hf3

theorem Loop.close (loop : Loop im h ready pay) (n i j : ℕ) (t : MachineState)
    (left : 2^25 - i = n) (cut : Cut ready i j t) :
    FixedSegment im h Done t (budget plan.blocks i j) (budget plan.ordinary i j) :=
  close_plan plan (fun i j a => bounds i j a plan.blocks (.inl rfl))
    (fun i j a => bounds i j a plan.ordinary (.inr rfl)) (by decide) (by decide)
    loop.active loop.scan loop.paid loop.reject n i j t left cut

variable {s : Submission} {x : Input s.sizes .sign}

theorem run_seg (O : ℕ) {B C : ℕ}
    (seg : FixedSegment (s.image .sign) h Done (initialState s .sign x) B O)
    (hC : O + ORACLE_QUERY_RISCV_CYCLES * B ≤ C) :
    let r := evalWithAnswerFn h (s.run .sign x)
    r.compressions ≤ B ∧ r.cycles ≤ C := by
  obtain ⟨hb,ho⟩ := seg.sound CYCLE_LIMIT
  have hc := (Nat.add_le_add ho (Nat.mul_le_mul_left ORACLE_QUERY_RISCV_CYCLES hb)).trans hC
  rw [Execution.residual_add (execute_hashCharged _ h _ _)] at hc
  dsimp only
  rw [s.run_compressions,s.run_cycles]
  exact ⟨hb,hc⟩

theorem Local.close (paths : Local s h x) :
    FixedSegment (s.image .sign) h Done (initialState s .sign x)
      (plan.blocks.total (2^22) 15) (plan.ordinary.total (2^22) 15) := by
  obtain ⟨ready,pay,entry,loop⟩ := paths
  exact entry.bind fun t ht => loop.close (2^25) 0 0 t rfl (.inl ht)

theorem totals :
    plan.blocks.total (2^22) 15 = 139844304 ∧ plan.ordinary.total (2^22) 15 = 48837822880 ∧
    plan.cycles (2^22) 15 = 67017582400 ∧ plan.cycles (2^22) 15 < CYCLE_LIMIT := by
  decide +kernel

theorem Local.run (paths : Local s h x) :
    let r := evalWithAnswerFn h (s.run .sign x)
    r.compressions ≤ 139844304 ∧ r.cycles ≤ 67017582400 :=
  run_seg 48837822880 (by rw [← totals.1, ← totals.2.1]; exact paths.close) (by decide)

theorem Local.terminates (paths : Local s h x) :
    (evalWithAnswerFn h (s.run .sign x)).cycles < CYCLE_LIMIT :=
  lt_of_le_of_lt paths.run.2 totals.2.2.2

theorem Local.not_unfinished (paths : Local s h x) :
    (evalWithAnswerFn h (execute (s.image .sign) CYCLE_LIMIT
      (initialState s .sign x))).exit ≠ .unfinished := by
  have bound := paths.terminates
  rw [s.run_cycles] at bound
  exact fun hu => (not_le_of_gt bound) (execute_unfinished_steps_le _ h _ _ hu)

theorem termination (s : Submission)
    (key : ∀ h x, (evalWithAnswerFn h (s.run .keygen x)).cycles < CYCLE_LIMIT)
    (sign : ∀ h (x : Input s.sizes .sign), Local s h x)
    (verify : ∀ h x, (evalWithAnswerFn h (s.run .verify x)).cycles < CYCLE_LIMIT) :
    s.Termination :=
  s.termination_of_cases key (fun h x => (sign h x).terminates) verify

end Alias29.U2752.LogCap
