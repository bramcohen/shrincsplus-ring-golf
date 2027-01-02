import SignLogLeafBuild2752
import SignLogUntilPrefix2752

/-! See docs/reduction/FreshLeafGuard2752.md. -/
namespace Alias29.U2752.SignerLog.Leaf
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer treePC)
open SignerLog.Scan.TargetStages.Issue (Prefix)
open LowerLeaf (base tailPC Exact)
open LowerLeaf.All (blocks cycleBound)

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1900000

variable {l : Layer} {s t : MachineState} {h : Hash} {k c b : ℕ}
variable {guard : MachineState → Prop}

/-- Exclusion at instruction sources in the leaf and helper window. -/
def ExcludesWindow (l : Layer) (guard : MachineState → Prop) : Prop :=
  ∀ u, (base l).toNat ≤ u.pc.toNat → u.pc.toNat < (tailPC l).toNat + 284 → ¬ guard u

def lowerPhaseGuard (l : Layer) (u : MachineState) : Prop :=
  u.pc = 0x1238 ∨ u.pc = match l with
    | .ht2 => treePC .ht1
    | .ht1 => treePC .ht0
    | .ht0 => 0x69cc

theorem lowerPhaseGuard_excludes (l : Layer) : ExcludesWindow l (lowerPhaseGuard l) := by
  intro u low high hit
  cases l <;> rcases hit with pc | pc <;> rw [pc] at low high <;>
    first | exact (of_decide_eq_false (by rfl)) low | exact (of_decide_eq_false (by rfl)) high

private theorem Inside.excludes (here : Inside l s) (outside : ExcludesWindow l guard)
    (r : Word) : ¬ guard (relink r s) := by
  apply outside <;> rw [here.active r]
  · change (base l).toNat ≤ s.pc.toNat
    have ordered : (base l).toNat ≤ (tailPC l).toNat := by cases l <;> decide
    simp only [Inside, body, helper, decide_eq_true_eq] at here
    omega
  · change s.pc.toNat < (tailPC l).toNat + 284
    simp only [Inside, body, helper, decide_eq_true_eq] at here
    omega

private theorem single_step (quiet : ¬ guard s) (run : Steps image s 1 c t) :
    Prefix image h guard s t 1 := by
  cases run with
  | step op step tail =>
    cases tail
    exact Prefix.ordinary quiet op step

theorem Invariant.guardedSteps (inv : Invariant l s) (r : Word)
    (outside : ExcludesWindow l guard) (run : Steps Signer.image s k c t) :
    Invariant l t ∧ Prefix image h guard (relink r s) (relink r t) k := by
  induction run with
  | refl => exact ⟨inv, Prefix.refl⟩
  | @step s u t i k c op step _ ih =>
    have here := (inv.fetched op).2.1
    have first : Steps Signer.image s 1 _ u := .step op step (.refl _)
    obtain ⟨next, moved⟩ := inv.steps r first
    obtain ⟨last, rest⟩ := ih next
    have front : Prefix image h guard (relink r s) (relink r u) 1 :=
      single_step (here.excludes outside r) moved
    exact ⟨last, by simpa only [Nat.add_comm] using front.trans rest⟩

theorem Invariant.guardedExact (inv : Invariant l s) (r : Word)
    (outside : ExcludesWindow l guard) (run : Exact h s t k c b) :
    Invariant l t ∧ Prefix image h guard (relink r s) (relink r t) k := by
  induction run with
  | steps st => exact inv.guardedSteps r outside st
  | @hash s op mode valid _ =>
    have here := (inv.fetched op).2.1
    obtain ⟨next, ask, write⟩ := inv.hash r (h (hashInput s)) op mode valid
    refine ⟨next, ?_⟩
    rw [← write, ← ask.input]
    exact Prefix.hash (here.excludes outside r) ask.op ask.mode ask.valid
  | trans _ _ first last =>
    obtain ⟨mid, front⟩ := first inv
    obtain ⟨next, back⟩ := last mid
    exact ⟨next, front.trans back⟩

theorem guarded_build (h : Hash) (pc : s.pc = base l) (sp : s.getReg .x2 = 0x18d0)
    (outside : ExcludesWindow l guard) :
    ∃ t tr k o, Trace h s t tr k o ∧ tr.length = blocks l ∧ o + 130 * tr.length ≤ cycleBound l ∧
      Built l h s t ∧ Prefix image h guard s t k := by
  obtain ⟨t,tr,k,o,trace,len,cost,built,v,c,path,start,finish⟩ := build_exact h pc sp
  have here : Inside l (s.setReg .x1 0) := .inl (by change body l s.pc = true; rw [pc]; cases l <;> decide)
  have inv : Invariant l (s.setReg .x1 0) := ⟨rfl, .inr here⟩
  have prefix := (inv.guardedExact (s.getReg .x1) outside path).2
  rw [start, ← finish] at prefix
  exact ⟨t,tr,k,o,trace,len,cost,built,prefix⟩

#print axioms lowerPhaseGuard_excludes
#print axioms Invariant.guardedSteps
#print axioms Invariant.guardedExact
#print axioms guarded_build
end Alias29.U2752.SignerLog.Leaf
