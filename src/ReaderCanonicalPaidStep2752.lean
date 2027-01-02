import ReaderCanonicalLowerTriples2752
import R9aPaymentChain2752

/-! A paid upper transition, as in ReaderCanonicalPaidStep2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.SignerLog (image)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (stop successPC missPC readTarget)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Endpoint TreePath treeRun)
open _root_.Uniform2752.Reuse.Mask.LogRows (extend_zero)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {x : Paid} {d w u o t : MachineState} {l : Layer} {y : ℕ}

theorem HandedAt.treeEndpoint {target : ℕ} {v z : MachineState}
    (a : HandedAt x d w l y u o t target v z) :
    (treeRun x.h u l).1.pc = successPC l ∧ readTarget (treeRun x.h u l).1 = target := by
  obtain ⟨k,pre,room⟩ := a.search.entry.pre
  obtain ⟨i,path,budget⟩ := a.search.path
  obtain ⟨j,tree,price⟩ := a.tree
  have cost : k+i+j ≤ allowance l := by omega
  have small : allowance l ≤ CYCLE_LIMIT := by cases l <;> decide
  have full : TreePath x.h l u v (k+i+j) := ⟨(pre.trans path).trans tree.path,tree.pc⟩
  rw [(full.result (cost.trans small)).1]
  exact ⟨tree.pc,a.step.1⟩

theorem Search.treeMiss (a : Search x d w l y u o t) (zero : t.getReg .x10 = 0) :
    (treeRun x.h u l).1.pc = missPC l := by
  obtain ⟨k,pre,room⟩ := a.entry.pre
  obtain ⟨i,path,budget⟩ := a.path
  obtain ⟨z,tail,miss⟩ := extend_zero path a.report.back zero
  have cost : k+(i+4) ≤ allowance l+4 := by omega
  have small : allowance l+4 ≤ CYCLE_LIMIT := by cases l <;> decide
  have atEnd : Endpoint image (stop l) z := Or.inl (Or.inr (Or.inl miss))
  have result : (treeRun x.h u l).1 = z :=
    congrArg Prod.fst ((pre.trans tail).finish atEnd (cost.trans small))
  exact (congrArg MachineState.pc result).trans miss

#print axioms HandedAt.treeEndpoint
#print axioms Search.treeMiss
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment

namespace Uniform2752.Reader.PaidCylinder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2754.Images (Bank)
open _root_.Alias29.U2752.Signer.Scan.Attached (Layer)
open _root_.Alias29.U2752.Signer.Scan.Attached.Route (row)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages (successPC missPC rowIndex readTarget)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Issue (treeRun)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5 (Paid Launch TaggedLeaf)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Payment (HandedAt Search)
open _root_.Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open _root_.Uniform2752.Digest (Place)
open _root_.Uniform2752.CountScreen (newCT)
open _root_.Uniform2752.GiveUp.LogRows (addr)
open _root_.Uniform2752.Reuse.Mask.LogRows (Tri Opp leaves fullBlock paidVisit Cylinders)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

theorem paidSelect_of_handoff {D : Finset Query} (hb : Bank.book ⊆ D)
    {p : Place} {l : Layer} {T : Tri (layerNumber l).val} {c : Fin (newCT (layerNumber l).succ.val)}
    {x : Paid} {d w u o t v z : MachineState} {y target : ℕ}
    (launch : Launch x d w) (hand : HandedAt x d w l y u o t target v z)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o T)
    (block : PaidCell D p l → Ans) (all : fullBlock block x.h) :
    ∃ b : Opp (layerNumber l).val,
      (paidCylinders p l T c).select block = some b ∧ ¬ paidVisit p l T c block ∧
      ∀ i : Fin (leaves (layerNumber l).val), row x.p l = i.val →
        target = (b i).val % newCT (layerNumber l).val := by
  obtain ⟨hit,read⟩ := hand.treeEndpoint
  obtain ⟨r,b,ok,matched,outputs⟩ := paid_covers hb p l T c launch hand.search.entry
    same carry tag hit block all
  exact ⟨b,Cylinders.select_of_success _ ok matched,paid_separate p l T c block r b ok matched,
    fun i hi => read.symm.trans (outputs i hi)⟩

theorem paidVisit_of_search_zero {D : Finset Query}
    {p : Place} {l : Layer} {T : Tri (layerNumber l).val} {c : Fin (newCT (layerNumber l).succ.val)}
    {x : Paid} {d w u o t : MachineState} {y : ℕ}
    (launch : Launch x d w) (search : Search x d w l y u o t) (zero : t.getReg .x10 = 0)
    (same : addr (rowIndex l).val x.p = addr (rowIndex l).val p)
    (carry : readTarget o = c.val) (tag : TaggedLeaf x.h l o T)
    (block : PaidCell D p l → Ans) (all : fullBlock block x.h) : paidVisit p l T c block := by
  have no : missPC l ≠ successPC l := by cases l <;> decide
  exact ⟨x,d,w,u,o,y,launch,search.entry,all,same,carry,tag,
    fun hit => no ((search.treeMiss zero).symm.trans hit)⟩

#print axioms paidSelect_of_handoff
#print axioms paidVisit_of_search_zero
end
end Uniform2752.Reader.PaidCylinder

namespace Uniform2752.Reuse.Mask.LogRows.Step
open ShrincsGolf _root_.Alias29.Shortage (Ans)
open _root_.Alias29.U2754.Images (Bank)
open _root_.Uniform2752.CountScreen (newCT)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 24000

variable {D : Finset Query} {A : Type} [Fintype A] {l : ℕ}
    {R : RowLayout D A} {H : Set D} (hb : Bank.book ⊆ D) (s : Step R H l)
    {a : A} {Y : D → Ans} {o : Opp (l+1)}

theorem row_at_prev (prev : s.prev a Y = some o) :
    (s.row hb).W a Y ↔
      s.zero a (tau hb l (s.tree a) Y) (outCarry _ s.pos o (s.index a))
        (fun j => Y (R.block a j)) := by
  let tagValue := tau hb l (s.tree a) Y
  let carry := outCarry _ s.pos o (s.index a)
  have tagged : s.tag hb a Y = some (a,tagValue,carry) := by
    simp only [tag, prev, Option.map_some, tagValue, carry]
  change (s.prev a Y).isSome = true ∧ (∃ t c, s.tag hb a Y = some (a,t,c) ∧
    s.zero a t c (fun j => Y (R.block a j))) ↔ _
  rw [prev,tagged]
  simp only [Option.isSome_some, true_and]
  constructor
  · rintro ⟨t,c,e,zero⟩
    have same := Option.some.inj e
    have et : tagValue = t := congrArg (fun p => p.2.1) same
    have ec : carry = c := congrArg (fun p => p.2.2) same
    rw [et,ec]
    exact zero
  · intro zero
    exact ⟨tagValue,carry,rfl,zero⟩

theorem next_at_prev (prev : s.prev a Y = some o)
    (sel : ∀ a, Tri l → Fin (newCT (l+1)) → (R.J a → Ans) → Option (Opp l)) :
    s.next hb sel a Y =
      sel a (tau hb l (s.tree a) Y) (outCarry _ s.pos o (s.index a)) (fun j => Y (R.block a j)) := by
  simp only [next,tag,prev,Option.map_some]

#print axioms row_at_prev
#print axioms next_at_prev
end
end Uniform2752.Reuse.Mask.LogRows.Step
