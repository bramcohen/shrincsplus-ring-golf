import R9aPaymentTag2752
import R9aPaymentRow2752

/-! See docs/reduction/R9aPaymentSearch2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer lower)
open Attached.Route (Report Picked HeadWord HeadFrame)
open Attached.Route.LowerCall (Preserved)
open Alias29.U2752.LogHeap.Logical.Traverse (heapAllowed)
open Issue (Prefix treeRun)
open LogCap (HasCounts)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {x : Paid} {l : Layer} {y : ℕ} {d w u s t : MachineState}
open SignerLog.CapIssue (Arrived arrived_of_prefix)
open SignerLog.CapIssue.Payment (join)
open Uniform2754.Calls.Digest (Stage)
open SignerLog.Scan (failedStage)
open Uniform2752.SignRows (Stages)
noncomputable section

theorem Search.arrived (r : Search x d w l y u s t) : Arrived u x.h t := by
  obtain ⟨_,pre,_⟩ := r.entry.pre
  obtain ⟨_,path,_⟩ := r.path
  exact arrived_of_prefix (pre.trans path)

theorem HandedAt.arrived {target : ℕ} {v z : MachineState}
    (r : HandedAt x d w l y u s t target v z) : Arrived u x.h v := by
  obtain ⟨_,tree,_⟩ := r.tree
  exact join r.search.arrived (arrived_of_prefix tree.path)

/-- These are the incoming tree checkpoints, before the reveal suffix. -/
inductive Chain (x : Paid) (d w : MachineState) : Layer → MachineState → Prop where
  | top : Arrived x.t x.h w → Chain x d w .ht2 w
  | mid {u s t v z : MachineState} : Chain x d w .ht2 u →
      HandedAt x d w .ht2 0 u s t (input x .ht1) v z → Chain x d w .ht1 v
  | low {u s t v z : MachineState} : Chain x d w .ht1 u →
      HandedAt x d w .ht1 (input x .ht1) u s t (input x .ht0) v z → Chain x d w .ht0 v

def Earlier (x : Paid) : Layer → Prop
  | .ht2 => True
  | .ht1 => (result x .ht2).2.1 = true
  | .ht0 => (result x .ht2).2.1 = true ∧ (result x .ht1).2.1 = true

theorem Chain.facts (c : Chain x d w l u) :
    Arrived x.t x.h u ∧ incoming x d w l (input x l) u ∧ Earlier x l := by
  induction c with
  | top arr => exact ⟨arr,⟨rfl,rfl⟩,trivial⟩
  | mid _ r ih => exact ⟨join ih.1 r.arrived,r.next,r.search.tag.mpr r.one⟩
  | low _ r ih => exact ⟨join ih.1 r.arrived,r.next,ih.2.2,r.search.tag.mpr r.one⟩

def Zero (x : Paid) (d w : MachineState) (l : Layer) (t : MachineState) : Prop :=
  ∃ u s, Chain x d w l u ∧ Search x d w l (input x l) u s t ∧ t.getReg .x10 = 0

theorem Zero.facts (a : Zero x d w l t) :
    Arrived x.t x.h t ∧
    LogCap.Back x.entry x.tree x.h (Signer.TopTokens.mark x.roots) x.fs x.i x.j x.p
      (LogCap.lowerRow l) t ∧ t.getReg .x10 = 0 ∧
    (stages x).outcome x.h x.p = Sum.inl (failedStage (LogCap.lowerRow l)) := by
  obtain ⟨u,s,c,r,zero⟩ := a
  have before := c.facts
  have no : (result x l).2.1 ≠ true :=
    fun yes => absurd (zero.symm.trans (r.tag.mp yes)) (by decide)
  refine ⟨join before.1 r.arrived,LogCap.lower_back x.scan r.entry.req r.report r.counts,zero,?_⟩
  have prev := before.2.2
  cases l with
  | ht2 =>
    change ((stages x).r3 x.h x.p).2.1 ≠ true at no
    rw [Stages.outcome,if_neg no]
    rfl
  | ht1 =>
    change ((stages x).r3 x.h x.p).2.1 = true at prev
    change ((stages x).r2 x.h x.p).2.1 ≠ true at no
    rw [Stages.outcome,if_pos prev,if_neg no]
    rfl
  | ht0 =>
    change ((stages x).r3 x.h x.p).2.1 = true ∧ ((stages x).r2 x.h x.p).2.1 = true at prev
    change ((stages x).r1 x.h x.p).2.1 ≠ true at no
    rw [Stages.outcome,if_pos prev.1,if_pos prev.2,if_neg no]
    rfl

def RingCut (x : Paid) (d w v : MachineState) : Prop :=
  ∃ u s t z, Chain x d w .ht0 u ∧
    HandedAt x d w .ht0 (input x .ht0) u s t (result x .ht0).2.2 v z

theorem RingCut.facts (c : RingCut x d w u) :
    Arrived x.t x.h u ∧ nextReady x d w .ht0 (result x .ht0).2.2 u ∧
    Earlier x .ht0 ∧ (result x .ht0).2.1 = true := by
  obtain ⟨_,_,_,_,pre,r⟩ := c
  exact ⟨join pre.facts.1 r.arrived,r.next,pre.facts.2.2,r.search.tag.mpr r.one⟩

theorem chain (launch : Launch x d w) (arr : Arrived x.t x.h w) :
    (∃ l t, Zero x d w l t) ∨ ∃ v, RingCut x d w v := by
  have c2 : Chain x d w .ht2 w := .top arr
  rcases compared launch c2.facts.2.1 with ⟨s,t,r,zero,_⟩|⟨_,_,_,a,_⟩
  · exact .inl ⟨.ht2,t,w,s,c2,r,zero⟩
  have c1 := Chain.mid c2 a
  rcases compared launch c1.facts.2.1 with ⟨s,t,r,zero,_⟩|⟨_,_,_,b,_⟩
  · exact .inl ⟨.ht1,t,_,s,c1,r,zero⟩
  have c0 := Chain.low c1 b
  rcases compared launch c0.facts.2.1 with ⟨s,t,r,zero,_⟩|⟨s,t,z,e,_⟩
  · exact .inl ⟨.ht0,t,_,s,c0,r,zero⟩
  exact .inr ⟨_,_,s,t,z,c0,e⟩

#print axioms Search.arrived
#print axioms HandedAt.arrived
#print axioms Chain.facts
#print axioms Zero.facts
#print axioms RingCut.facts
#print axioms chain
end
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
