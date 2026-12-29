import Top2752ScanLoopW

/-!
# Entering the wide completion loop from a batch cursor

`complete_w` simulates `moreB` from seek to full. A full list exits immediately.
For an idle cursor the machine draws from the complete child prefixes. For a live
cursor it first reaches `have` in 15 ordinary steps and resumes the old queue,
including the case in which that queue is empty.

For each oracle branch, the exact compression charge is the increase in the list
length. `complete_w_bound` uses only the parent and child capacities for the step
allowance. This stops at PC 300 before the completion write and combine.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists capacity)
set_option autoImplicit false

variable {im : Image} {b : Word} {T : Leaves} {P : Nat} {K : Ch}
  {s : MachineState} {es : List Ent} {sm : Nat} {q : List (Nat × Nat)}

/-- The live-cursor path spends six steps reaching the join and nine reaching `have`. -/
private theorem resume_w (c : HT3.Matched.Blocks im b) (lo : 2 ≤ P) (hi : P < 412)
    (pc : s.pc = TopCombine.loc b 141) (p4 : s.getReg .x4 = addr P) (p7 : s.getReg .x7 = 1)
    (h : HeldW T P K s es) (room : es.length < capAt P) {t k f : Nat}
    (st : stepOf s P = t) (cur : curOf s P = (lists (partnerFrame P t)).toNat + 32 * k)
    (part : k ≤ partners t) (idx : k ≤ if t % 2 = 0 then K.Y.length else K.X.length)
    (draw : t < K.X.length + K.Y.length) (fuel : mu P K es (t + 1) ≤ f) :
    SimRun im s (runB P K f es (t + 1)
        ((newP P K.X K.Y t).filter fun p => decide (k ≤ partnerIdx t p)))
      (15 + (2 * f + 2) * unitB P K)
      (fun u xs cost => LoopOutW b T P K s u xs ∧ Fair cost ∧
        es.length + cost.blocks = xs.length) := by
  obtain ⟨u, run₁, pc₁, frame, ku⟩ := seek_join c.scan pc lo hi p4 h.env.root
    (h.env.statics P (by omega) le_rfl (by omega)) h.node.finish room
  have mem₁ := getMem_of_mem ku.mem
  have hu := h.keep24 lo hi (RegsPreserved.ports (kept_visit ku) ports_visit) (fun p _ => mem₁ p)
  obtain ⟨st₁, cur₁⟩ := step_cur_eq (P := P) (mem₁ (frameAt P 24))
  have su := st₁.trans st
  obtain ⟨v, run₂, pc₂, kv, haveB⟩ := live_have_b c.scan pc₁ (by omega) hi frame
    ((ku.regs .x7 (by decide)).trans p7) (hu.env.statics P (by omega) le_rfl (by omega))
    (k := k) (by rw [su, cur₁, cur])
  rw [su] at haveB
  have mem₂ := getMem_of_mem kv.mem
  have hv := hu.keep24 lo hi (RegsPreserved.ports (kept_visit kv) ports_visit) (fun p _ => mem₂ p)
  have sv := (step_cur_eq (P := P) (mem₂ (frameAt P 24))).1.trans su
  have run := run₁.trans run₂
  have loop := claimHw_all c T K lo hi f v es t k pc₂ haveB hv sv part idx draw room fuel
  refine (SimRun.steps_then run loop).conseq le_rfl ?_
  rintro w xs cost ⟨cost', ⟨result, fair, blocks⟩, -, rfl⟩ -
  refine ⟨result.pre ?_ (fun p _ _ => (mem₂ p).trans (mem₁ p)), (fair_steps run).add fair, ?_⟩
  · exact fun r hr => ((kept_visit kv) r hr).trans ((kept_visit ku) r hr)
  · simpa only [ExecCost.add, Nat.zero_add] using blocks

theorem complete_w (c : HT3.Matched.Blocks im b) (lo : 2 ≤ P) (hi : P < 412)
    (pc : s.pc = TopCombine.loc b 141) (p4 : s.getReg .x4 = addr P) (p7 : s.getReg .x7 = 1)
    (h : HeldW T P K s es) (cursor : CursorB s P K.X K.Y sm q)
    (draws : sm ≤ K.X.length + K.Y.length) (f : Nat) (fuel : mu P K es sm ≤ f) :
    SimRun im s (runB P K f es sm q) ((2 * f + 3) * unitB P K)
      (fun u xs cost => LoopOutW b T P K s u xs ∧ Fair cost ∧
        es.length + cost.blocks = xs.length) := by
  have base : 15 ≤ unitB P K := by unfold unitB; omega
  by_cases full : capAt P ≤ es.length
  · rw [runB, moreB_full f full]
    exact (full_exit_w c lo hi pc p4 p7 h full).conseq
      (le_trans (by omega : 4 ≤ unitB P K) (Nat.le_mul_of_pos_left _ (by omega)))
      (fun _ _ _ result _ => result)
  rcases cursor with ⟨zero, rfl, step⟩ | ⟨t, k, rfl, step, part, idx, cur, rfl⟩
  · exact (claim0w_all c T K lo hi f s es sm pc p4 p7 h zero step fuel).conseq
      (Nat.mul_le_mul_right _ (by omega)) (fun _ _ _ result _ => result)
  · have run := resume_w c lo hi pc p4 p7 h (by omega) step cur part idx (by omega) fuel
    have cost : (2 * f + 3) * unitB P K = (2 * f + 2) * unitB P K + unitB P K := by ring
    exact run.conseq (by omega) (fun _ _ _ result _ => result)

/-- The completion allowance with child capacities `L` and `R`. -/
def completeSteps (P : Nat) : Nat :=
  let X := capacity (2 * P) + capacity (2 * P + 1)
  (2 * (capAt P + X) + 3) * (100 + 8 * X + 7 * capAt P)

theorem complete_w_bound (c : HT3.Matched.Blocks im b) (lo : 2 ≤ P) (hi : P < 412)
    (pc : s.pc = TopCombine.loc b 141) (p4 : s.getReg .x4 = addr P) (p7 : s.getReg .x7 = 1)
    (h : HeldW T P K s es) (cursor : CursorB s P K.X K.Y sm q)
    (draws : sm ≤ K.X.length + K.Y.length) :
    SimRun im s (runB P K (capAt P + K.X.length + K.Y.length) es sm q) (completeSteps P)
      (fun u xs cost => LoopOutW b T P K s u xs ∧ Fair cost ∧
        es.length + cost.blocks = xs.length ∧ cost.blocks ≤ capAt P) := by
  have run := complete_w c lo hi pc p4 p7 h cursor draws
    (capAt P + K.X.length + K.Y.length) (by unfold mu; omega)
  refine run.conseq ?_ ?_
  · have := h.dX
    have := h.dY
    have := h.capX
    have := h.capY
    unfold completeSteps unitB
    exact Nat.mul_le_mul (by omega) (by omega)
  · rintro u xs cost ⟨result, fair, blocks⟩ -
    exact ⟨result, fair, blocks, by have := result.held.node.bound; omega⟩

#print axioms complete_w
#print axioms complete_w_bound

end Alias29.U2752.Top.Mem
