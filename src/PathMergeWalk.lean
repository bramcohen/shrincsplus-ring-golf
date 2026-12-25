import PathMergeSteps
import VerificationPathStages

/-! §3.4. One reference call, including JAL, HASH and RET. A real
image still has to supply the call site and code, prepare the two
children in order, and process the returned node. -/

namespace Alias29.U2752.PathMerge
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open VerifyStages PathSlots
set_option autoImplicit false

/-- Fetch the caller's JAL and check its actual destination. -/
def Site (im : Image) (s : MachineState) (p : Pair) :=
  Args s p ∧ ∃ off, fetch im s = some (.base (.JAL .x1 off)) ∧
    CodeAt im (s.pc + signExtend21 off) code

structure Output (s : MachineState) (a : BitVec 256) (t : MachineState) : Prop where
  pc : t.pc = s.pc + 4#64
  node : (t.getReg .x11 ++ t.getReg .x10) = parent a
  hi : t.getReg .x12 = 0#64
  regs : RegsPreserved clobber s t
  mem : ∀ w : Word, w.toNat < 4096 ∨ 4192 ≤ w.toNat → t.getMem w = s.getMem w

variable {im : Image} {s : MachineState} {p : Pair}

private theorem link {off : BitVec 21} (op : fetch im s = some (.base (.JAL .x1 off))) :
    (s.pc + 4#64) &&& ~~~1#64 = s.pc + 4#64 := by
  have align : s.pc.toNat % 4 = 0 := by
    unfold fetch at op
    split at op
    · rename_i h
      exact h.2
    · contradiction
  have even : (s.pc + 4#64).toNat % 2 = 0 := by
    rw [BitVec.toNat_add, show (4#64).toNat = 4 by rfl]
    omega
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  by_cases low : i = 0
  · subst i
    have bit : (s.pc + 4#64).getLsbD 0 = false := by
      rw [BitVec.getLsbD, Nat.testBit_zero, even]
      rfl
    rw [BitVec.getLsbD_and, bit, Bool.false_and]
  · simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    simp [low]

/-- Split at the unique HASH. The ordinary traces give both the
one-block path segment and the simulation against the exact query. -/
theorem Site.steps (site : Site im s p) :
    ∃ u, Steps im s 18 18 u ∧ fetch im u = some (.base .ECALL) ∧
      u.getReg .x5 = 0 ∧ hashArgumentsValid u = true ∧ hashInput u = p.query ∧
      ∀ a, ∃ t, Steps im (writeHash u a) 11 14 t ∧ Output s a t := by
  obtain ⟨args, off, op, hc⟩ := site
  let base := s.pc + signExtend21 off
  let r := (s.setReg .x1 (s.pc + 4#64)).setPC base
  have hr : Args r p := args
  obtain ⟨before, fetch, mode, valid, query⟩ := prepare_steps hc (s := r) rfl hr
  refine ⟨_, (Steps.of_jal_ra op).trans before, fetch, mode, valid, query, ?_⟩
  intro a
  obtain ⟨pc, node, hi, regs⟩ := result r base a
  refine ⟨_, reduce_steps hc r a, pc.trans (link op), node, hi, ?_, frame r base a⟩
  intro reg keep
  have ne : reg ≠ .x1 := fun e => keep (e ▸ by simp [clobber])
  rw [regs reg keep, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ ne.symm]

theorem Site.sim (site : Site im s p) :
    SimRun im s (hQuery p.query) 30 (fun t a c =>
      Output s a t ∧ c = ⟨30, 32 + ORACLE_QUERY_RISCV_CYCLES, 1, 1⟩) := by
  obtain ⟨u, before, fetch, mode, valid, query, after⟩ := site.steps
  have first := SimRun.steps_then before (SimRun.of_hash fetch mode valid query)
  refine SimRun.then_steps_var (M := 11) first ?_
  rintro v a c ⟨d, ⟨rfl, rfl⟩, _, rfl⟩ _
  obtain ⟨t, run, out⟩ := after a
  exact ⟨11, 14, t, le_rfl, run, out, rfl⟩

theorem Site.segment (site : Site im s p) :
    Segment im (fun t => ∃ a, Output s a t) s 1 32 := by
  obtain ⟨u, before, fetch, mode, valid, query, after⟩ := site.steps
  have tail : Segment im (fun t => ∃ a, Output s a t) u ((hashInput u).blocks + 0) 14 := by
    refine .hash fetch mode valid ?_
    intro a
    obtain ⟨t, run, out⟩ := after a
    exact .steps run (.next ⟨a, out⟩)
  rw [query] at tail
  exact .steps before tail

/-- Provide `Walk.step` by composing a hash-free setup, the reference
call and a hash-free update. Either caller segment can stop early. -/
theorem slot {before after : Nat} {R : MachineState → Pair → Prop} {B : Boundary}
    (setup : Segment im (fun u => ∃ p, R u p ∧ Site im u p) s 0 before)
    (update : ∀ u p a t, R u p → Output u a t → Segment im B t 0 after) :
    Segment im B s 1 (before + 32 + after) := by
  rw [Nat.add_assoc]
  refine Segment.bind (b' := 1) setup ?_
  rintro u ⟨p, hu, site⟩
  refine site.segment.bind (b' := 0) ?_
  rintro t ⟨a, out⟩
  exact update u p a t hu out

/-- The public slot index selects the preparation and update proofs.
The caller still supplies the path-specific finish (including any
remaining HASH blocks). This works at either short-path flag. -/
def walk {a b : Fin 2} {g : Fin 5} {A B : Boundary}
    (inv : Nat → Boundary) (R : Nat → MachineState → Pair → Prop) (before after : Nat → Nat)
    (start : ∀ s, A s → inv (first a b g) s)
    (setup : ∀ j : Fin (count a b g),
      let k := (address (a := a) (b := b) ⟨g,j⟩).val
      ∀ s, inv k s → Segment im (fun u => ∃ p, R k u p ∧ Site im u p) s 0 (before k))
    (update : ∀ j : Fin (count a b g),
      let k := (address (a := a) (b := b) ⟨g,j⟩).val
      ∀ u p ans t, R k u p → Output u ans t → Segment im (inv (k+1)) t 0 (after k))
    (finish : Stage im (inv (first a b g + count a b g)) B (extra g)) :
    Walk im a b g A B where
  inv := inv
  cost k := before k + 32 + after k
  start := start
  step j s hs := slot (setup j s hs) (update j)
  finish := finish

#print axioms Site.steps
#print axioms Site.sim
#print axioms Site.segment
#print axioms slot
#print axioms walk
end Alias29.U2752.PathMerge
