import R3uCut2752
import SignLogLowerReturnDone2752

/-! See R3uEntry2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Alias29.U2752.LogHeap.Logical (source)
open Alias29.U2752.LogHeap.Logical.Upper (layerNumber)
open Uniform2752.Reuse.Mask.LogRows (Tri storesTri threeWords)
open Issue (Prefix treeRun)
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000
variable {x : Paid} {d w u o s v : MachineState} {l : Layer} {y : ℕ}

theorem Entry.zero_report (a : Entry x d w l y u o) (launch : Launch x d w)
    (bad : (treeRun x.h u l).1.pc ≠ successPC l) :
    ∃ r i, Prefix image x.h (stop l) o r i ∧ r.pc = resultPC l ∧ r.getReg .x10 = 0 := by
  obtain ⟨_,r,i,path,budget,rep,_,_,matching,_⟩ := entryProduct launch a
  refine ⟨r,i,path,rep.back,matching.2 ?_⟩
  intro yes
  have one := (matching.1 yes).1
  have prev := a.req.toSaved.move rep.frame rep.base
  obtain ⟨cur,pairs,pick⟩ := rep.selected one
  have args := pick.inputs prev (cur.trans a.req.cursor)
  obtain ⟨z,j,tree,price,_⟩ := PathWindow.cut x.h args rep.back one
  obtain ⟨k,pre,room⟩ := a.pre
  have full : Issue.TreePath x.h l u z (k+i+j) :=
    ⟨(pre.trans path).trans tree.path,tree.pc⟩
  have small : allowance l ≤ CYCLE_LIMIT := by cases l <;> decide
  have len : j ≤ 684 * Attached.Route.depth x.p l + 682 := price
  have eq := (full.result (by omega)).1
  exact bad ((congrArg (fun state : MachineState => state.pc) eq).trans tree.pc)

def TaggedLeaf (h : Hash) (l : Layer) (o : MachineState) (t : Tri (layerNumber l).val) :=
  ∃ s v, LowerFrames.Leaf l (resultPC l) o s ∧ Leaf.Built l h s v ∧ storesTri l v t

theorem Entry.tagged_builder (a : Entry x d w l y u o)
    {t : Tri (layerNumber l).val} (leaf : TaggedLeaf x.h l o t) :
    ∃ v qs, Builder x.h l o v qs ∧ storesTri l v t := by
  obtain ⟨s,v,lead,built,tag⟩ := leaf
  obtain ⟨z,r,qs,_,build,other,out,_⟩ := buildOne x.h a.req.pc a.req.base a.req.link
  have seed : LowerLeaf.seedWords r = LowerLeaf.seedWords s := by
    unfold LowerLeaf.seedWords
    rw [other.mem 24 (by decide) (by decide),other.mem 16 (by decide) (by decide),
      lead.mem 24 (by decide) (by decide),lead.mem 16 (by decide) (by decide)]
  have tree := (other.kept .x11 (by decide)).trans (lead.kept .x11 (by decide)).symm
  refine ⟨z,qs,build,?_⟩
  intro j b
  have len : LogHeap.Logical.leaves l = Uniform2752.Reuse.Mask.LogRows.leaves (layerNumber l).val :=
    by cases l <;> rfl
  have bound : j.val < LogHeap.Logical.leaves l := by rw [len]; exact j.isLt
  have eq (k : ℕ) (hk : k < 9) := agreement out built seed tree bound hk
  refine Eq.trans ?_ (tag j b)
  unfold threeWords
  have := b.isLt
  rw [eq (k := 3*b.val) (by omega),eq (k := 3*b.val+1) (by omega),
    eq (k := 3*b.val+2) (by omega)]

#print axioms Entry.zero_report
#print axioms Entry.tagged_builder
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
end
