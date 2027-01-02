import VerifierSiblingSteps

/-! Finish the range check and join the two paths at the start of
orderPair. A rejected low field instead runs straight to HALT. -/
namespace Alias29.U2752.Verifier.Sibling
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Wire (pathMod)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def count (m : ℕ) := if m &&& (m-1) = 0 then 15 else 46
def cycles (m : ℕ) := if m &&& (m-1) = 0 then 24 else 91

structure Rejected (im : Image) (s t : MachineState) : Prop extends Frame s t where
  steps : Steps im s 45 90 t
  pc : t.pc = s.pc + 180
  halt : fetch im t = some (.base .ECALL)
  mode : t.getReg .x5 = 1
  status : t.getReg .x10 = 1

variable {im : Image} {s t : MachineState} {k : Fin 4} {i : Fin 36} {m q : ℕ}

private theorem Checked.finish (c : Checked s t m q) (code : CodeAt im s.pc sibling)
    (split : m &&& (m-1) ≠ 0) (ok : body m q (current s) < 2^120) :
    ∃ u, Steps im t 3 3 u ∧ Done s u m q := by
  have pc := c.pc
  rw [if_pos ok] at pc
  have run := symRun_reloc insert rfl (CodeAt.sub code 46 3 (by decide)) t pc trivial
  refine ⟨_, run, ⟨⟨c.next, ?_, c.mem⟩, bv_reloc_off _ _ 4140 _ rfl, ?_⟩⟩
  · exact c.regs.trans (SymState.regsPreserved (st := insert.res.st) (clob := scratch)
      (by decide) t _) (fun _ h => h) (fun _ h => h)
  · have out := insert_eq (t.getReg .x6) (t.getReg .x7) (t.getReg .x10)
      (c.result.trans_lt ok) (by rw [c.digit]; omega)
    rw [← value, c.result, c.digit] at out
    rw [recover, if_neg split]
    exact out

/-- Every continuing execution reaches the first instruction after
the sibling block with the reconstructed value and the next pointer. -/
theorem Entry.run (e : Entry s k i q) (code : CodeAt im s.pc sibling)
    (ok : Good (pathMod k i) q (current s)) :
    ∃ t, Steps im s (count (pathMod k i)) (cycles (pathMod k i)) t ∧
      Done s t (pathMod k i) q := by
  unfold count cycles
  by_cases h : pathMod k i &&& (pathMod k i - 1) = 0
  · rw [if_pos h, if_pos h]
    exact e.masked_run code h
  · rw [if_neg h, if_neg h]
    obtain ⟨t, pre, c⟩ := e.checked code h
    obtain ⟨u, post, done⟩ := c.finish code h (ok.resolve_left h)
    exact ⟨u, pre.trans post, done⟩

theorem Entry.reject (e : Entry s k i q) (code : CodeAt im s.pc sibling)
    (bad : ¬ Good (pathMod k i) q (current s)) : ∃ t, Rejected im s t := by
  have split : pathMod k i &&& (pathMod k i - 1) ≠ 0 := fun h => bad (.inl h)
  obtain ⟨t, pre, c⟩ := e.checked code split
  have pc := c.pc
  rw [if_neg (fun h => bad (.inr h))] at pc
  have run := symRun_reloc deny rfl (CodeAt.sub code 43 2 (by decide)) t pc trivial
  have here : _ = s.pc + 180 := bv_reloc_off s.pc (BitVec.ofNat 64 (4*43)) 4104 180 rfl
  let u := deny.res.st.toState t (4104 + (s.pc + 172 - 4096))
  refine ⟨u, ⟨⟨c.next, ?_, c.mem⟩, pre.trans run, here, ?_, rfl, rfl⟩⟩
  · exact c.regs.trans (SymState.regsPreserved (st := deny.res.st) (clob := scratch)
      (by decide) t _) (fun _ h => h) (fun _ h => h)
  · exact (CodeAt.fetch_at code 45 0x73 rfl u here).trans rfl

theorem Rejected.execute (r : Rejected im s t) (fuel : ℕ) :
    Riscv.execute im (fuel + 46) s = pure ⟨.failure, t, 91, 0⟩ := by
  rw [show fuel + 46 = fuel + 1 + 45 from rfl, r.steps.execute,
    execute_halt fuel r.halt r.mode, r.status, map_pure]
  rfl

end Alias29.U2752.Verifier.Sibling
