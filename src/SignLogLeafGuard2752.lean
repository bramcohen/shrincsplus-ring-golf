import SignLogLeafPrefix2752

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

variable {l : Layer} {s : MachineState}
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

theorem guarded_build (h : Hash) (pc : s.pc = base l) (sp : s.getReg .x2 = 0x18d0)
    (outside : ExcludesWindow l guard) :
    ∃ t tr k o, Trace h s t tr k o ∧ tr.length = blocks l ∧ o + 130 * tr.length ≤ cycleBound l ∧
      Built l h s t ∧ Prefix image h guard s t k := by
  obtain ⟨t,tr,k,o,trace,len,cost,built,v,c,path,start,finish⟩ := build_exact h pc sp
  have here : Inside l (s.setReg .x1 0) := .inl (by change body l s.pc = true; rw [pc]; cases l <;> decide)
  have inv : Invariant l (s.setReg .x1 0) := ⟨rfl, .inr here⟩
  have prefix := (inv.both_avoiding (s.getReg .x1)
    (fun _ here => here.excludes outside (s.getReg .x1)) path).2.1
  rw [start, ← finish] at prefix
  exact ⟨t,tr,k,o,trace,len,cost,built,prefix⟩

#print axioms lowerPhaseGuard_excludes
#print axioms guarded_build
end Alias29.U2752.SignerLog.Leaf
