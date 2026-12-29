import SignLogPaid2752
import EvaluatedHashStep

/-! The two skips of the signer with the failure log. Follow the ordinary
instructions, the one digest HASH, and the branch back or through the final
reject. The paid path is never needed. On the capped image (`SignLogCapLive2752`) the scan
continues while the next index is below `bound (15 - (k+1))` and rejects otherwise. -/

namespace Alias29.U2752.SignerLog.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Contest hiding Outside
open Alias29.SignRetry
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Mark Place pick)
open Alias29.U2752.Signer.Scan (Frame reply Outside Invariant Records TFixed atHash halt)
open Alias29.U2752.SignerLog.Cap (advance tested Live bound limitOf)
open Alias29.U2752.SignerLog.History (im)
open Alias29.U2752.SignerLog.Keys (LogInv)
open DigestGate (ticks)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1200000
attribute [local irreducible] SaltWire.index SaltWire.hide

variable {entry s t : MachineState} {h : Hash} {mark : Mark} {inv : Invariant}
  {n k j c : ℕ} {st : St}

/-- At the counter test the slot, failure history and all data outside the
salt and reply buffers survive, even if the last branch falls through. -/
structure SkipExit (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (n k : ℕ) (st : St) (s u : MachineState) : Prop where
  counter : u.getReg .x25 = BitVec.ofNat 64 (2^25 - n)
  outside : ∀ x, Outside x → u.getMem x = s.getMem x
  last : ¬ 2^25 - n < bound (15 - (k+1)) → u.pc = 0x136c
  more : 2^25 - n < bound (15 - (k+1)) → Live entry h mark inv n (k+1)
    (st.1, Function.update st.2 (Refresh.pos (2^25) n)
      (h (SaltWire.index entry h (2^25 - (n+1))))) u

theorem SkipExit.log (out : SkipExit entry h mark inv n k st s t)
    (before : LogInv st.1 s) : LogInv st.1 t :=
  before.frame (fun i hi => out.outside _ (log_outside i hi))

private theorem skip_tail (l : Live' entry h mark inv (n+1) (k+1) st s) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    (∀ p, pick mark a = some p → Records inv) → Phys.selectPhys mark st.1 a = none →
    t.pc = DigestGate.nextPC 0x1358 mark a → Frame s t →
    (∀ x, t.getMem x = (reply s a).getMem x) →
    ∃ u j c, Steps im t j c u ∧ j ≤ c ∧ c ≤ 322 ∧
      (pick mark a = none → j = 2 ∧ c = 2) ∧ SkipExit entry h mark inv n k st s u := by
  intro a records miss pc f mem
  have bound := l.1.fuel.2
  have ix : 2^25 - (n+1) + 1 = 2^25 - n := by omega
  cases picked : pick mark a with
  | none =>
    have loc : t.pc = 0x1364 := by rw [pc, DigestGate.nextPC, picked]; rfl
    have run := skip' l.1.ready (by omega) loc f
    refine ⟨_, _, _, run, le_rfl, by decide, fun _ => ⟨rfl, rfl⟩,
      ?_, f.mem, fun last => l.1.stop last f, fun more => l.1.more more f⟩
    exact congrArg (BitVec.ofNat 64) ix
  | some p =>
    have loc : t.pc = 0x1360 := by rw [pc, DigestGate.nextPC, picked]; rfl
    obtain ⟨j, c, u, run, le, cap, out⟩ :=
      live_history' l.1 (records p picked) l.2 picked (t := t.setPC 0x1378)
        rfl (f.setPC _) mem
    rcases out with ⟨_, dest, adv⟩ | ⟨hit, _⟩
    · have counter : u.getReg .x25 = BitVec.ofNat 64 (2^25 - n) := by rw [adv.counter, ix]
      have restore := restore_steps' dest (Nat.sub_le _ _) (Alias29.U2752.SignerLog.Cap.bound_le _)
        counter ((adv.keep _ (by decide)).trans l.1.ready.limit)
      refine ⟨_, _, _, ((jump' loc).trans run).trans restore, by omega, by omega, ?_,
        counter, adv.outside, fun last => l.1.markedStop last u,
        fun more => l.1.markedNext more counter adv.keep adv.outside⟩
      simp
    · rw [Phys.select'_eq, miss] at hit
      cases hit

/-- `j` and `c` count only the instructions and cycles after the target
comparison. The prefix takes 12 ordinary instructions, one HASH, and
`59 + ticks a` instructions at `89 + ticks a` ordinary cycles. -/
structure SkipRun (entry : MachineState) (h : Hash) (mark : Mark) (inv : Invariant)
    (n k : ℕ) (st : St) (s t : MachineState) (j c : ℕ) : Prop extends
    SkipExit entry h mark inv n k st s t where
  bounded : j ≤ c ∧ c ≤ 322
  direct : pick mark (h (SaltWire.index entry h (2^25 - (n+1)))) = none → j = 2 ∧ c = 2
  trace :
    let q := SaltWire.index entry h (2^25 - (n+1))
    TFixed im h (Eq t) s [q] 1 (101 + ticks (h q) + c)
  run :
    let q := SaltWire.index entry h (2^25 - (n+1))
    ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel + (72 + ticks (h q) + j)) s) =
      (evalWithAnswerFn h (Riscv.execute im fuel t)).charge (231 + ticks (h q) + c) 1

/-- The history tables are used only if the digest matches the target. -/
theorem skip_run (l : Live' entry h mark inv (n+1) (k+1) st s) :
    let a := h (SaltWire.index entry h (2^25 - (n+1)))
    (∀ p, pick mark a = some p → Records inv) → Phys.selectPhys mark st.1 a = none →
    ∃ u j c, SkipRun entry h mark inv n k st s u j c := by
  intro a records miss
  let q := SaltWire.index entry h (2^25 - (n+1))
  obtain ⟨t, route, pc, f, mem⟩ := Alias29.U2752.Signer.Scan.Log.route l.1.ready l.1.target a
  obtain ⟨u,j,c,tail,le,cap,direct,out⟩ := skip_tail l records miss pc f mem
  obtain ⟨prep, op, one, _⟩ := Alias29.U2752.Signer.Scan.Log.call l.1.ready
  have rest := route.trans tail
  refine ⟨u, j, c, out, ⟨le, cap⟩, direct, ?_, ?_⟩
  · have after : TFixed im h (Eq u) (atHash s) [q] (q.blocks + 0) (89 + ticks a + c + 0) :=
      .hash op (.steps rest (.next rfl))
    rw [show q.blocks = 1 from one] at after
    change TFixed im h (Eq u) s [q] 1 (101 + ticks a + c)
    rw [show 101 + ticks a + c = 12 + (89 + ticks a + c) by omega]
    exact .steps prep after
  · have front : ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel + 13) s) =
        (evalWithAnswerFn h (Riscv.execute im fuel (reply s a))).charge 142 1 := by
      intro fuel
      rw [show fuel + 13 = fuel + 1 + 12 from rfl, prep.execute, evalWithAnswerFn_map,
        evaluated_hash_step h fuel op.op op.mode op.valid, op.input, one, charge_charge]
      rfl
    intro _ fuel
    change evalWithAnswerFn h (Riscv.execute im (fuel + (72 + ticks a + j)) s) =
      (evalWithAnswerFn h (Riscv.execute im fuel u)).charge (231 + ticks a + c) 1
    rw [show fuel + (72 + ticks a + j) = fuel + (59 + ticks a + j) + 13 by omega,
      front, rest.execute, evalWithAnswerFn_map, charge_charge,
      show 142 + (89 + ticks a + c) = 231 + ticks a + c by omega]

/-- A skip below the cap advances only the counter and answer tape. -/
theorem SkipRun.again (run : SkipRun entry h mark inv n k st s t j c)
    (log : LogInv st.1 s) (more : 2^25 - n < bound (15 - (k+1))) :
    Live' entry h mark inv n (k+1)
      (st.1, Function.update st.2 (Refresh.pos (2^25) n)
        (h (SaltWire.index entry h (2^25 - (n+1))))) t :=
  ⟨run.more more, run.log log⟩

/-- Once the next index reaches the cap the three remaining instructions add no further
block. -/
theorem SkipRun.rejected (run : SkipRun entry h mark inv n k st s t j c)
    (stop : ¬ 2^25 - n < bound (15 - (k+1))) :
    let q := SaltWire.index entry h (2^25 - (n+1))
    ∀ fuel, evalWithAnswerFn h (Riscv.execute im (fuel + (75 + ticks (h q) + j)) s) =
      ⟨.failure, halt t, 234 + ticks (h q) + c, 1⟩ := by
  intro q fuel
  rw [show fuel + (75 + ticks (h q) + j) = fuel + 3 + (72 + ticks (h q) + j) by omega,
    run.run, failure' (run.last stop)]
  simp only [Execution.charge]
  congr 1
  dsimp only [q]
  omega

#print axioms SkipExit.log
#print axioms skip_run
#print axioms SkipRun.again
#print axioms SkipRun.rejected
end Alias29.U2752.SignerLog.Scan
