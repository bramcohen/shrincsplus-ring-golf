import ReaderPaidSearchReturn2752

/-! Three-step invariant of ReaderPaidSearchReturn2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.SignerLog.CapIssue (Arrived)
open Issue (treeRun)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {x : Paid} {l : Layer} {d w u : MachineState}

def PaidStep (x : Paid) (d w : MachineState) (l : Layer) (c v : ℕ) : Prop :=
  ∀ {before caller : MachineState}, Entry x d w l (input x l) before caller →
    readTarget caller = c →
    (treeRun x.h before l).1.pc = successPC l ∧ readTarget (treeRun x.h before l).1 = v

theorem Chain.paidStep (chainAt : Chain x d w l u) (launch : Launch x d w)
    {c v : ℕ} (step : PaidStep x d w l c v)
    (carry : ∀ {s}, Entry x d w l (input x l) u s → readTarget s = c) :
    ∃ s t z, HandedAt x d w l (input x l) u s t (result x l).2.2 (treeRun x.h u l).1 z ∧
      (result x l).2.2 = v := by
  obtain ⟨s,t,r⟩ := search launch chainAt.facts.2.1
  obtain ⟨hit,out⟩ := step r.entry (carry r.entry)
  obtain ⟨z,h⟩ := r.handoff_of_tree hit
  exact ⟨s,t,z,h,h.step.1.symm.trans out⟩

theorem ringCut_of_paidSteps (launch : Launch x d w) (arr : Arrived x.t x.h w)
    {a b c v : ℕ} (first : readTarget w = a)
    (topStep : PaidStep x d w .ht2 a b)
    (midStep : PaidStep x d w .ht1 b c)
    (lowStep : PaidStep x d w .ht0 c v) :
    (∃ z, RingCut x d w z) ∧ (result x .ht0).2.2 = v := by
  have c₂ : Chain x d w .ht2 w := .top arr
  obtain ⟨_,_,_,r₂,e₂⟩ := c₂.paidStep launch topStep (by
    intro s entry
    have eq : s = w := entry.prior
    exact (congrArg readTarget eq).trans first)
  have c₁ := Chain.mid c₂ r₂
  obtain ⟨_,_,_,r₁,e₁⟩ := c₁.paidStep launch midStep (by
    intro s entry
    rcases entry.target with ⟨bad,_⟩ | eq
    · cases bad
    · exact eq.trans e₂)
  have c₀ := Chain.low c₁ r₁
  obtain ⟨s,t,z,r₀,e₀⟩ := c₀.paidStep launch lowStep (by
    intro s entry
    rcases entry.target with ⟨bad,_⟩ | eq
    · cases bad
    · exact eq.trans e₁)
  exact ⟨⟨_,_,s,t,z,c₀,r₀⟩,e₀⟩

#print axioms Chain.paidStep
#print axioms ringCut_of_paidSteps
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
