import R9aPaymentHandoff2752

/-! See docs/reduction/R9aPaymentSearch2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer lower revealSteps advanceCost)
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Attached.Route (Report Picked HeadWord HeadFrame)
open Attached.Route.LowerCall (Preserved)
open Alias29.U2752.LogHeap.Logical.Traverse (heapAllowed)
open Issue (Prefix treeRun)
open LogCap (HasCounts)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {x : Paid} {l : Layer} {y : ℕ} {d w u s t : MachineState}
open Uniform2752.SignRows (AddressStages)
open scoped Classical
noncomputable section

def stages (x : Paid) := (program x.v).S x.r x.a

def input (x : Paid) : Layer → ℕ
  | .ht2 => 0
  | .ht1 => ((stages x).r3 x.h x.p).2.2
  | .ht0 => ((stages x).r2 x.h x.p).2.2

def result (x : Paid) : Layer → ℕ × Bool × ℕ
  | .ht2 => (stages x).r3 x.h x.p
  | .ht1 => (stages x).r2 x.h x.p
  | .ht0 => (stages x).r1 x.h x.p

theorem leafFlag {L : Type} (f : L → Uniform2752.Digest.Place) (j i : L)
    (x : Paid) (l : Layer) :
    (evalWithAnswerFn x.h (AddressStages.selectLeaf
      (fromLeaf (fun a => run x.v l (input x l) (f a)) j l) i)).2.1 = true ↔
    (evalWithAnswerFn x.h (run x.v l (input x l) (f j))).1.pc = successPC l := by
  simp only [AddressStages.select_eval,fromLeaf,evalWithAnswerFn_bind,
    evalWithAnswerFn_pure,Uniform2752.SignRows.Record.value,decide_eq_true_eq]

theorem flag (x : Paid) (l : Layer) :
    (result x l).2.1 = true ↔
    (evalWithAnswerFn x.h (run x.v l (input x l) (baseAt x.p l))).1.pc = successPC l := by
  cases l with
  | ht2 => exact leafFlag (fun c => (0,0,c,x.p.2.2.2)) 0 x.p.2.2.1 x .ht2
  | ht1 => exact leafFlag (fun b => (0,b,x.p.2.2)) 0 x.p.2.1 x .ht1
  | ht0 => exact leafFlag (fun a => (a,x.p.2)) 0 x.p.1 x .ht0

theorem Search.tag (r : Search x d w l (input x l) u s t) :
    (result x l).2.1 = true ↔ t.getReg .x10 = 1 := by
  rw [flag]
  refine ⟨fun pc => (r.compare.1 pc).1,fun one => ?_⟩
  by_contra miss
  exact absurd ((r.compare.2 miss).symm.trans one) (by decide)

theorem Search.carryWithSteps (r : Search x d w l (input x l) u s t)
    (hit : (result x l).2.1 = true) :
    ∃ z, HandedAt x d w l (input x l) u s t (result x l).2.2 (treeRun x.h u l).1 z ∧
      (∃ n c, Steps image t n c (treeRun x.h u l).1) ∧
      (∃ c, Steps image (treeRun x.h u l).1 (revealSteps l + advanceCost l) c z) := by
  cases l with
  | ht2 =>
    exact (Issue.Pass.transfer (v := x.v) (h := x.h) (w := u)
      (fun c => (0,0,c,x.p.2.2.2)) 0 x.p.2.2.1 .ht2 0 r.passWithSteps hit).1
  | ht1 =>
    exact (Issue.Pass.transfer (v := x.v) (h := x.h) (w := u)
      (fun b => (0,b,x.p.2.2)) 0 x.p.2.1 .ht1 (input x .ht1) r.passWithSteps hit).1
  | ht0 =>
    exact (Issue.Pass.transfer (v := x.v) (h := x.h) (w := u)
      (fun a => (a,x.p.2)) 0 x.p.1 .ht0 (input x .ht0) r.passWithSteps hit).1

theorem Search.carry (r : Search x d w l (input x l) u s t)
    (hit : (result x l).2.1 = true) :
    ∃ z, HandedAt x d w l (input x l) u s t (result x l).2.2 (treeRun x.h u l).1 z := by
  obtain ⟨z,hand,_,_⟩ := r.carryWithSteps hit
  exact ⟨z,hand⟩

/-- The comparison applies to the very caller where the physical search stops. -/
theorem compared (launch : Launch x d w) (inc : incoming x d w l (input x l) u) :
    (∃ s t, Search x d w l (input x l) u s t ∧ t.getReg .x10 = 0 ∧
      (result x l).2.1 ≠ true) ∨
    ∃ s t z, HandedAt x d w l (input x l) u s t (result x l).2.2
      (treeRun x.h u l).1 z ∧ (result x l).2.1 = true := by
  obtain ⟨s,t,r⟩ := search launch inc
  by_cases hit : (result x l).2.1 = true
  · obtain ⟨z,hand⟩ := r.carry hit
    exact .inr ⟨s,t,z,hand,hit⟩
  · exact .inl ⟨s,t,r,r.compare.2 (mt (flag x l).mpr hit),hit⟩

#print axioms leafFlag
#print axioms flag
#print axioms Search.tag
#print axioms Search.carryWithSteps
#print axioms Search.carry
#print axioms compared
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
